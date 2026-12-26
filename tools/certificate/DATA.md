# Certificate data (published outside the repository)

The enclosure tables are **not** committed here: GitHub rejects files larger than
100 MB (and warns above 50 MB), while the tables are 7.6 GB in total. They are
published as release assets instead:

<https://github.com/lyl7780/goldbach-proofs/releases/tag/window-cert-v1>

## Assets

| asset | range | rows | bytes | sha256 |
|---|---|---|---|---|
| `cert_a.txt` | `[8e9, 1e10]`, step `2e5` | 33,720,000 | 2,049,899,957 | `253ac71febbfa1cd246d0d0a9e411bad9531bbbc6cd294dd1c7346cddf1b7c75` |
| `cert_b.part1.txt` | `[1e10, 1e12]` adaptive | 28,224,136 | 1,799,999,941 | `719dc04b393b3ec485dbd5ad10ec5270de986a4a8d1d1fc5dd811dac13c6f738` |
| `cert_b.part2.txt` | " | 27,004,531 | 1,799,999,942 | `8e451ba9821d1c391a5ed81e519138843b2af9a6b1cb6200a2a9f7ddd1569a1b` |
| `cert_b.part3.txt` | " | 26,639,677 | 1,799,999,978 | `313060d75ff4b4448c5a42b5f7039f6da95a7cc7bedfc3d05f78c2600c720b2c` |
| `cert_b.part4.txt` | " | 10,834,478 | 736,165,879 | `b1f69e241f16c447c147682050b1196813f0597d7b04d3a45916ffb74cbe4b2e` |
| `MANIFEST.txt` | checksums | — | 676 | — |

`cert_b.txt` is split because of GitHub's 2 GB per-asset limit:

```
cat cert_b.part1.txt cert_b.part2.txt cert_b.part3.txt cert_b.part4.txt > cert_b.txt
sha256sum cert_b.txt
```

## Row format

```
q a l r L U
```

with `L <= psi(l;q,a) * 1e6` and `psi(r;q,a) * 1e6 <= U`; the corridor
`max(r/phi(q) - L/1e6, U/1e6 - l/phi(q)) <= 4*sqrt(l) + log(l)` was checked at
emission for every row (0 failures in both tables).

## Checks performed on the published data

* coverage keyed by `(q, a)`: rows tile `[10^10, 10^12]` contiguously, 0 gaps,
  3372 classes, every class ends exactly at `10^12`;
* boundary consistency at `n = 10^10`: for 2120 compared classes the second
  table's lower bound never exceeds the first table's upper bound
  (`L_b <= U_a`, 0 violations; maximum gap 682.6 psi-units, consistent with the
  `+-1`-per-prime margins);
* generator self-tests: the Python implementation matches brute-force
  factorisation on `[1000, 2000]` (248 enclosure checks, 0 violations).

## Regenerating instead of downloading

The tables are reproducible from the committed generator (see `README.md`):

```
# first half, uniform step
cert_gen.exe 8000000000 10000000000 cert_a.txt 200000 105
# second half, adaptive grid
cert_gen.exe 10000000000 1000000000000 cert_b.txt 200000 105
```

About 6.4 h on one core for the second half; the output is deterministic.

## Caveat

This is data, not a proof. Lean's kernel cannot replay it (see the `decide`
measurements in discussions #3817 and #3914), so it is only consumable under an
audited-data import mechanism such as the one requested in #3914 — or not needed
at all if the platform trusts BMOR Theorem 1.9 directly, in which case
`window_of_thm19` closes the window segment mechanically.
