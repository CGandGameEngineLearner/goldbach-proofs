import Conjectures.TriangleLogSaving.Gz01.Checker

namespace Gz01

abbrev ce : Cert := Cert.E
abbrev cs (w : Nat) : Cert := Cert.L1 w
abbrev cl (ops : List Nat) : Cert := Cert.L ops
abbrev cb (ops : List Nat) (t : Nat) (l r : Cert) : Cert := Cert.B ops t l r
abbrev cb0 (t : Nat) (l r : Cert) : Cert := Cert.B [] t l r
abbrev cb1 (w t : Nat) (l r : Cert) : Cert := Cert.B [w] t l r
abbrev cd (ops : List Nat) (d : Nat) (p n x : Cert) : Cert := Cert.D ops d p n x
abbrev cd0 (d : Nat) (p n x : Cert) : Cert := Cert.D [] d p n x
abbrev cd1 (w d : Nat) (p n x : Cert) : Cert := Cert.D [w] d p n x

end Gz01
