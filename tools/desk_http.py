"""Shared transport for the desk's public, unauthenticated JSON endpoints."""

import gzip
import urllib.request
import zlib


def read_public(url: str, timeout: float) -> bytes:
    # The desk can return 406 for clients that only accept identity encoding.
    request = urllib.request.Request(url, headers={"Accept": "application/json", "Accept-Encoding": "gzip"})
    with urllib.request.urlopen(request, timeout=timeout) as response:
        encoding = response.headers.get("Content-Encoding", "").strip().lower()
        data = response.read()
    if encoding in ("", "identity"):
        return data
    if encoding != "gzip":
        raise OSError(f"unexpected content encoding: {encoding}")
    try:
        return gzip.decompress(data)
    except (EOFError, zlib.error) as exc:
        raise OSError("incomplete or invalid gzip response") from exc
