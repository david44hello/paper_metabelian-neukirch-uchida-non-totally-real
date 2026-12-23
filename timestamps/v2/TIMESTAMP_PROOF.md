# Cryptographic Timestamp Proof — paper_metabelian-neukirch-uchida-non-totally-real (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_metabelian-neukirch-uchida-non-totally-real (v2)`
- **Proof Package Generated:** `2026-12-23 16:31:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2a758617705993a0231e6aa154871949e3c13985452df91b13d239af6584a69b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 16:31:32 UTC** (signed by DigiCert, serial `0xFE8BE9886651438102E2BC039383C0D6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `metabelian_neukirch_uchida_non_totally_real_v2_frozen.pdf` | 725,188 | `80feace353a135c08ddb40f9cd9df168bfcb9dcfe076109f4dff2208bcd53f90` |
| `metabelian_neukirch_uchida_non_totally_real_v2_source.zip` | 28,286 | `b3af07ef6fe38ca2ed919db7b6d8ac075ccd0b6f52822ae0c967926bcb78a1e3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2a758617705993a0231e6aa154871949e3c13985452df91b13d239af6584a69b`) at **`2026-12-23 16:31:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `metabelian_neukirch_uchida_non_totally_real_v2_frozen.pdf.tsr` certifies `metabelian_neukirch_uchida_non_totally_real_v2_frozen.pdf` (SHA-256 `80feace353a135c08ddb40f9cd9df168bfcb9dcfe076109f4dff2208bcd53f90`) at **`2026-12-23 16:31:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2a758617705993a0231e6aa154871949e3c13985452df91b13d239af6584a69b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `metabelian_neukirch_uchida_non_totally_real_v2_frozen.pdf.ots` certifies `metabelian_neukirch_uchida_non_totally_real_v2_frozen.pdf` (SHA-256 `80feace353a135c08ddb40f9cd9df168bfcb9dcfe076109f4dff2208bcd53f90`) — **Pending Bitcoin confirmation — submitted 2026-12-23 16:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25572652
- **GitHub:** https://github.com/david44hello/paper_metabelian-neukirch-uchida-non-totally-real/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25572652`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_metabelian-neukirch-uchida-non-totally-real/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_metabelian-neukirch-uchida-non-totally-real`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_metabelian-neukirch-uchida-non-totally-real (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `metabelian_neukirch_uchida_non_totally_real_v2_frozen.pdf` and `metabelian_neukirch_uchida_non_totally_real_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
