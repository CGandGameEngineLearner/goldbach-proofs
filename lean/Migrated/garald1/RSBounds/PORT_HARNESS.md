# Discharge build harness

`lakefile.example.toml` is the Adapter-style project used to verify the port.
Adjust the absolute paths, then:

```text
lake build RSBounds.Moebius003.Complete
lake build TernaryGoldbach.Prelim.LiouvilleBound
lake build CoprimeDischarge
```

`GRHDischarge.lean` is the minimal GRH adapter (`finiteRH_rs75` only);
`CoprimeDischarge.lean` proves `CoprimeMoebiusDischarge.coprimeMoebiusLogBound`.
The full build and scope notes are in `../PORTING.md`.
