# Signed timestamps

DigiCert and FreeTSA are independent timestamp services. [manifest.txt](manifest.txt) lists the SHA-256 digests of 388 files in release v2.0.0. Both services issued RFC 3161 timestamps for the digest of this list on 31 December 2026. DigiCert recorded 04:39:46 UTC and FreeTSA recorded 04:39:47.223 UTC. This is evidence that these files existed at that time. README.md and CITATION.cff are not on the list. Release v2.1.0 proves the same theorem from the same tables, but many of its Lean files differ, so compare the list with a checkout of v2.0.0.

From the repository root, check the two signatures with OpenSSL.

```sh
openssl ts -verify -data timestamps/manifest.txt -in timestamps/digicert.tsr -CAfile timestamps/digicert.pem
openssl ts -verify -data timestamps/manifest.txt -in timestamps/freetsa.tsr -CAfile timestamps/freetsa.pem
```

Then compare the files of v2.0.0 with the list. The last command prints `OK` for each file.

```sh
git clone --no-checkout . ../growth-1324-v2.0.0 && cd ../growth-1324-v2.0.0
git checkout --detach v2.0.0
sha256sum -c timestamps/manifest.txt
```

The `.pem` files are the root certificates of the two services. You can compare
them with the copies published by [DigiCert](https://www.digicert.com/kb/digicert-root-certificates.htm)
and [FreeTSA](https://freetsa.org/index_en.php).
