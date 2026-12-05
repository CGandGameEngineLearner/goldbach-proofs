# Lean interface for the enclosure tables

`WindowInterface.lean` is the bridge between the certificate rows
(`q a l r L U`) and the window statement. It is stated for an abstract monotone
`f` and modulus `B`; the concrete instantiation used in the proof development is

```
f = psiAP q a     -- sum of von Mangoldt over one residue class (monotone)
B = phi(q)
```

It proves

```
(every row satisfies Encl and the corridor)  ==>  |f n - n/B| <= 4*sqrt(n) + log(n)
```

on any interval `[lo, hi]` that the rows cover, and reduces each row to the
corridor check at the **left** endpoint (`4*sqrt(l) + log(l)`).

## What this is (and is not)

* It **is** a machine-checked reduction: the only remaining obligation is the
  data (`L <= f l`, `f r <= U` for each row), or equivalently BMOR Theorem 1.9.
* It **is not** a proof of the window tasks: `Encl` is a hypothesis, not a
  theorem. A proof submission cannot carry such a hypothesis — the frozen
  statement must be *proved*, and the only ways to obtain `Encl` are a kernel
  replay (measured impossible, see discussions #3817 and #3914) or a trusted
  data/theorem module.

So this file is what a proof would look like *modulo* the data. If the platform
ever accepts an audited data import, this file plus the table is a complete
proof; if it accepts BMOR Theorem 1.9 as an import instead, the window segment
follows from `window_of_thm19` and no table is needed at all.
