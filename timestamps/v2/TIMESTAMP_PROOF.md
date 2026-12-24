# Cryptographic Timestamp Proof — paper_solar-mhs-virial-free-energy (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_solar-mhs-virial-free-energy (v2)`
- **Proof Package Generated:** `2026-12-24 06:18:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c559b7e339b6b3b0a427d8db64ace745f978aa18b155fcba0729aa3da158b51a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 06:18:18 UTC** (signed by DigiCert, serial `0x1517BD8B88A3414438C28218AEA96359`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 06:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `solar_mhs_virial_free_energy_v2.pdf` | 1,002,894 | `2db52d28681266506b00e586c3b389bb48dc61ab31e38f5b530cebb8aaa5acca` |
| `solar_mhs_virial_free_energy_v2.tex` | 121,816 | `a790a243915208cd4b14fe32b84a8be135592614c68ca457b751936c1e0e95ae` |
| `solar_mhs_virial_free_energy_v2_source.zip` | 287,785 | `2dfb38fd83e52e91354eb073454f4377068e2a596a2bead1e88749106b5b85ac` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c559b7e339b6b3b0a427d8db64ace745f978aa18b155fcba0729aa3da158b51a`) at **`2026-12-24 06:18:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `solar_mhs_virial_free_energy_v2.pdf.tsr` certifies `solar_mhs_virial_free_energy_v2.pdf` (SHA-256 `2db52d28681266506b00e586c3b389bb48dc61ab31e38f5b530cebb8aaa5acca`) at **`2026-12-24 06:18:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c559b7e339b6b3b0a427d8db64ace745f978aa18b155fcba0729aa3da158b51a`) — **Pending Bitcoin confirmation — submitted 2026-12-24 06:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `solar_mhs_virial_free_energy_v2.pdf.ots` certifies `solar_mhs_virial_free_energy_v2.pdf` (SHA-256 `2db52d28681266506b00e586c3b389bb48dc61ab31e38f5b530cebb8aaa5acca`) — **Pending Bitcoin confirmation — submitted 2026-12-24 06:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25567379
- **GitHub:** https://github.com/david44hello/paper_solar-mhs-virial-free-energy/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25567379`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_solar-mhs-virial-free-energy/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_solar-mhs-virial-free-energy`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_solar-mhs-virial-free-energy (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `solar_mhs_virial_free_energy_v2.pdf` and `solar_mhs_virial_free_energy_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
