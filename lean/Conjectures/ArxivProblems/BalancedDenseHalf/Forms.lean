import Conjectures.ArxivProblems.BalancedDenseHalf.Poly

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

inductive Expr where
  | lit : Nat → Expr
  | input : Nat → Expr
  | plus : Expr → Expr → Expr
  | minus : Expr → Expr → Expr
  | times : Expr → Nat → Expr
  | mul : Expr → Expr → Expr

def Expr.apply (v : Nat → Jet) : Expr → Jet
  | .lit n => Jet.val n
  | .input i => v i
  | .plus a b => (a.apply v).plus (b.apply v)
  | .minus a b => (a.apply v).minus (b.apply v)
  | .times a n => (a.apply v).scale n
  | .mul a b => (a.apply v).mul (b.apply v)

def p0 : Expr := (.minus (.times (.minus (.minus (.plus (.mul (.plus (.input 0) (.lit 500000)) (.minus (.lit 500000) (.input 0))) (.times (.input 4) 1000000)) (.times (.input 5) 1000000)) (.times (.input 6) 1000000)) 3249) (.lit 850000000000000))
def p1 : Expr := (.minus (.mul (.plus (.input 0) (.lit 500000)) (.plus (.input 0) (.lit 500000))) (.times (.input 4) 4000000))
def p2 : Expr := (.minus (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0))) (.times (.input 5) 3000000))
def p3 : Expr := (.minus (.mul (.plus (.input 0) (.lit 500000)) (.minus (.lit 500000) (.input 0))) (.times (.plus (.times (.input 5) 2) (.input 6)) 1000000))
def p4 : Expr := (.minus (.mul (.minus (.lit 500000) (.input 0)) (.plus (.times (.input 0) 2) (.lit 200000))) (.times (.input 6) 1000000))
def p5 : Expr := (.plus (.mul (.plus (.minus (.mul (.plus (.input 0) (.lit 500000)) (.times (.input 0) 2)) (.times (.input 4) 2000000)) (.times (.plus (.times (.input 5) 2) (.input 6)) 1000000)) (.plus (.times (.input 0) 2) (.lit 200000))) (.times (.mul (.plus (.input 0) (.lit 500000)) (.input 6)) 1000000))
def p6 : Expr := (.plus (.mul (.minus (.times (.plus (.input 0) (.lit 500000)) 1000000) (.times (.minus (.minus (.plus (.mul (.plus (.input 0) (.lit 500000)) (.minus (.lit 500000) (.input 0))) (.times (.input 4) 1000000)) (.times (.input 5) 1000000)) (.times (.input 6) 1000000)) 2)) (.plus (.times (.input 0) 2) (.lit 200000))) (.times (.input 6) 1000000000000))
def p7 : Expr := (.minus (.mul (.plus (.input 0) (.lit 500000)) (.input 0)) (.times (.input 4) 2000000))
def p8 : Expr := (.plus (.times (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000)) 4) (.times (.mul (.input 0) (.input 0)) 3249))
def p9 : Expr := (.minus (.input 4) (.input 7))
def p10 : Expr := (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8))
def p11 : Expr := (.minus (.mul (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.times (.minus (.input 4) (.input 7)) 4000000))
def p12 : Expr := (.minus (.mul (.input 0) (.input 1)) (.times (.input 7) 1000000))
def p13 : Expr := (.minus (.mul (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) (.input 1)) (.times (.input 7) 1000000))
def p14 : Expr := (.minus (.mul (.input 0) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.times (.minus (.times (.input 4) 2) (.input 7)) 1000000))
def p15 : Expr := (.plus (.mul (.minus (.plus (.times (.input 8) 1000000) (.mul (.times (.input 0) 2) (.input 1))) (.times (.input 7) 1000000)) (.plus (.times (.input 0) 2) (.lit 200000))) (.times (.mul (.input 1) (.input 6)) 1000000))
def p16 : Expr := (.plus (.mul (.minus (.plus (.times (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)) 1000000) (.mul (.times (.input 0) 2) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) (.times (.minus (.times (.input 4) 2) (.input 7)) 1000000)) (.plus (.times (.input 0) 2) (.lit 200000))) (.times (.mul (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) (.input 6)) 1000000))
def p17 : Expr := (.minus (.mul (.minus (.lit 500000) (.input 0)) (.input 1)) (.times (.input 8) 1000000))
def p18 : Expr := (.minus (.mul (.minus (.lit 500000) (.input 0)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.times (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)) 1000000))
def p19 : Expr := (.minus (.lit 0) (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000)))
def p20 : Expr := (.minus (.plus (.mul (.mul (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.times (.mul (.mul (.input 0) (.input 0)) (.minus (.input 4) (.input 7))) 3249000000)) (.times (.mul (.mul (.input 0) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8))) 3249000000))
def p21 : Expr := (.minus (.input 0) (.input 1))
def p22 : Expr := (.plus (.plus (.mul (.mul (.minus (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000)) (.times (.input 8) 3249000000)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.times (.mul (.mul (.minus (.input 0) (.input 1)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.minus (.input 7) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 3249000000)) (.times (.mul (.mul (.minus (.input 0) (.input 1)) (.minus (.input 0) (.input 1))) (.minus (.input 4) (.input 7))) 3249000000))
def p23 : Expr := (.minus (.times (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) 1000000) (.minus (.lit 500000000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))))
def p24 : Expr := (.minus (.mul (.plus (.minus (.mul (.times (.input 0) 2) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.times (.minus (.times (.input 4) 2) (.input 7)) 1000000)) (.times (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)) 1000000)) (.minus (.lit 500000) (.input 0))) (.times (.mul (.input 6) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) 1000000))
def p25 : Expr := (.minus (.plus (.plus (.minus (.times (.mul (.minus (.lit 500000000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))) 3249) (.lit 212500000000000000000000000)) (.times (.mul (.mul (.input 2) (.input 2)) (.minus (.input 4) (.input 7))) 3249000000)) (.times (.mul (.mul (.input 3) (.input 3)) (.input 5)) 3249000000)) (.times (.mul (.mul (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)) (.input 2)) (.input 3)) 3249000000))
def p26 : Expr := (.plus (.plus (.minus (.minus (.plus (.minus (.times (.plus (.times (.minus (.input 4) (.input 5)) 1000000000000000000) (.mul (.minus (.times (.minus (.lit 500000) (.input 0)) 1000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))) (.minus (.lit 500000000000) (.minus (.times (.minus (.lit 500000) (.input 0)) 1000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3)))))) 3249) (.lit 212500000000000000000000000)) (.times (.mul (.mul (.input 5) (.input 3)) (.input 3)) 3249000000)) (.times (.mul (.input 6) (.minus (.lit 1000000) (.input 3))) 3249000000000000)) (.times (.mul (.input 2) (.minus (.times (.input 4) 2) (.input 7))) 3249000000000000)) (.times (.mul (.mul (.input 2) (.input 2)) (.minus (.input 4) (.input 7))) 3249000000)) (.times (.mul (.mul (.input 2) (.minus (.lit 1000000) (.input 3))) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8))) 3249000000))
def p27 : Expr := (.minus (.times (.plus (.input 9) (.times (.input 4) 2)) 1000000) (.mul (.plus (.input 0) (.lit 500000)) (.input 0)))
def p28 : Expr := (.minus (.mul (.input 2) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.minus (.lit 500000000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))))
def p29 : Expr := (.minus (.minus (.plus (.times (.minus (.input 4) (.input 5)) 1000000000000) (.mul (.input 0) (.minus (.times (.minus (.lit 500000) (.input 0)) 1000000) (.times (.mul (.minus (.lit 500000) (.input 0)) (.input 3)) 2)))) (.times (.mul (.input 6) (.minus (.lit 1000000) (.input 3))) 1000000)) (.times (.mul (.input 2) (.minus (.minus (.times (.input 4) 2) (.input 7)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 1000000))
def p30 : Expr := (.minus (.lit 0) (.minus (.times (.plus (.input 9) (.times (.input 4) 2)) 1000000) (.mul (.plus (.input 0) (.lit 500000)) (.input 0))))
def p31 : Expr := (.minus (.lit 0) (.minus (.mul (.input 2) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.minus (.lit 500000000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3)))))
def p32 : Expr := (.minus (.lit 0) (.minus (.minus (.plus (.times (.minus (.input 4) (.input 5)) 1000000000000) (.mul (.input 0) (.minus (.times (.minus (.lit 500000) (.input 0)) 1000000) (.times (.mul (.minus (.lit 500000) (.input 0)) (.input 3)) 2)))) (.times (.mul (.input 6) (.minus (.lit 1000000) (.input 3))) 1000000)) (.times (.mul (.input 2) (.minus (.minus (.times (.input 4) 2) (.input 7)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 1000000)))
def p33 : Expr := (.minus (.plus (.minus (.plus (.times (.minus (.mul (.plus (.input 1) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.plus (.times (.input 7) 30) (.input 1))) (.times (.plus (.input 7) (.minus (.times (.input 4) 2) (.input 7))) 1000000)) 10) (.times (.mul (.mul (.input 10) (.input 10)) (.input 1)) 3)) (.times (.mul (.times (.input 10) 2) (.input 7)) 30000)) (.times (.mul (.mul (.input 11) (.input 11)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) 3)) (.times (.mul (.times (.input 11) 2) (.plus (.input 7) (.times (.minus (.input 4) (.input 7)) 2))) 30000))
def p34 : Expr := (.minus (.plus (.minus (.plus (.times (.minus (.mul (.plus (.times (.input 1) 4) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.plus (.times (.input 7) 30) (.input 1))) (.times (.plus (.times (.input 7) 4) (.minus (.times (.input 4) 2) (.input 7))) 1000000)) 5) (.times (.mul (.mul (.input 10) (.input 10)) (.input 1)) 6)) (.times (.mul (.times (.input 10) 2) (.input 7)) 30000)) (.times (.mul (.mul (.input 11) (.input 11)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) 6)) (.times (.mul (.times (.input 11) 2) (.plus (.input 7) (.minus (.input 4) (.input 7)))) 60000))
def p35 : Expr := (.minus (.plus (.minus (.plus (.times (.minus (.mul (.plus (.times (.input 1) 4) (.times (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) 9)) (.plus (.times (.input 7) 30) (.input 1))) (.times (.plus (.times (.input 7) 4) (.times (.minus (.times (.input 4) 2) (.input 7)) 9)) 1000000)) 5) (.times (.mul (.mul (.input 10) (.input 10)) (.input 1)) 6)) (.times (.mul (.times (.input 10) 2) (.times (.input 7) 3)) 30000)) (.times (.mul (.mul (.input 11) (.input 11)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) 6)) (.times (.mul (.times (.input 11) 2) (.plus (.input 7) (.times (.minus (.input 4) (.input 7)) 3))) 60000))
def p36 : Expr := (.minus (.plus (.minus (.plus (.times (.minus (.mul (.plus (.input 1) (.times (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) 4)) (.plus (.times (.input 7) 30) (.input 1))) (.times (.plus (.input 7) (.times (.minus (.times (.input 4) 2) (.input 7)) 4)) 1000000)) 10) (.times (.mul (.mul (.input 10) (.input 10)) (.input 1)) 3)) (.times (.mul (.times (.input 10) 2) (.times (.input 7) 2)) 30000)) (.times (.mul (.mul (.input 11) (.input 11)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) 3)) (.times (.mul (.times (.input 11) 2) (.plus (.input 7) (.times (.minus (.input 4) (.input 7)) 4))) 30000))
def p37 : Expr := (.minus (.plus (.minus (.plus (.times (.plus (.times (.minus (.mul (.plus (.input 1) (.times (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) 4)) (.plus (.times (.input 7) 30) (.input 1))) (.times (.plus (.input 7) (.times (.minus (.times (.input 4) 2) (.input 7)) 4)) 1000000)) 2) (.times (.mul (.times (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) 9) (.minus (.input 4) (.input 7))) 15)) 5) (.times (.mul (.mul (.input 10) (.input 10)) (.input 1)) 3)) (.times (.mul (.times (.input 10) 2) (.times (.input 7) 2)) 30000)) (.times (.mul (.mul (.input 11) (.input 11)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) 3)) (.times (.mul (.times (.input 11) 2) (.plus (.input 7) (.times (.minus (.input 4) (.input 7)) 5))) 30000))
def p38 : Expr := (.minus (.plus (.times (.minus (.mul (.plus (.input 0) (.lit 500000)) (.plus (.times (.input 7) 30) (.input 1))) (.times (.input 4) 2000000)) 10) (.times (.mul (.mul (.input 10) (.input 10)) (.plus (.input 0) (.lit 500000))) 3)) (.times (.mul (.times (.input 10) 2) (.times (.input 4) 2)) 30000))
def p39 : Expr := (.minus (.plus (.minus (.plus (.times (.plus (.mul (.plus (.times (.plus (.times (.input 0) 2) (.lit 200000)) 1200000) (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0)))) (.input 6)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.plus (.mul (.minus (.input 0) (.times (.input 0) 2)) (.input 8)) (.mul (.minus (.input 0) (.times (.input 0) 2)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))))) 100) (.mul (.mul (.input 10) (.input 10)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 1)))) (.times (.mul (.times (.input 10) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 8))) 10000)) (.mul (.mul (.input 11) (.input 11)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))))) (.times (.mul (.times (.input 11) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 10000))
def p40 : Expr := (.minus (.plus (.minus (.plus (.times (.plus (.mul (.plus (.times (.plus (.times (.input 0) 2) (.lit 200000)) 1200000) (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0)))) (.input 6)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.plus (.mul (.minus (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) (.times (.input 0) 2)) (.input 8)) (.mul (.minus (.input 0) (.times (.input 0) 2)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))))) 100) (.mul (.mul (.input 10) (.input 10)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 1)))) (.times (.mul (.times (.input 10) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 8))) 10000)) (.mul (.mul (.input 11) (.input 11)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))))) (.times (.mul (.times (.input 11) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 10000))
def p41 : Expr := (.minus (.plus (.minus (.plus (.times (.plus (.times (.mul (.plus (.times (.plus (.times (.input 0) 2) (.lit 200000)) 1200000) (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0)))) (.input 6)) 120) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.plus (.times (.mul (.minus (.lit 0) (.times (.input 0) 2)) (.plus (.times (.input 5) 2) (.input 6))) 120) (.minus (.mul (.plus (.input 0) (.lit 500000)) (.plus (.times (.input 7) 30) (.input 1))) (.times (.input 4) 2000000))))) 5) (.times (.mul (.mul (.input 10) (.input 10)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 1))) 6)) (.times (.mul (.times (.input 10) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.times (.input 8) 2) (.input 7)))) 30000)) (.times (.mul (.mul (.input 11) (.input 11)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) 6)) (.times (.mul (.times (.input 11) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.times (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)) 2) (.minus (.times (.input 4) 2) (.input 7))))) 30000))
def p42 : Expr := (.minus (.plus (.minus (.plus (.plus (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.plus (.times (.mul (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000)) (.plus (.times (.input 4) 2) (.input 9))) 1000000) (.times (.mul (.mul (.mul (.times (.input 0) 2) (.input 0)) (.input 0)) (.input 9)) 3249))) (.times (.mul (.input 0) (.minus (.mul (.plus (.times (.plus (.times (.input 0) 2) (.lit 200000)) 1200000) (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0)))) (.input 6)) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.times (.input 0) 2)) (.plus (.times (.input 5) 2) (.input 6))))) 3249000000)) (.times (.mul (.mul (.input 10) (.input 10)) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.input 1))) 32490000)) (.times (.mul (.times (.input 10) 2) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.input 8))) 324900000000)) (.times (.mul (.mul (.input 11) (.input 11)) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) 32490000)) (.times (.mul (.times (.input 11) 2) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 324900000000))
def p43 : Expr := (.minus (.times (.plus (.input 0) (.lit 500000)) 77) (.times (.input 4) 400))
def p44 : Expr := (.minus (.times (.input 1) 77) (.times (.input 7) 200))
def p45 : Expr := (.minus (.times (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) 77) (.times (.minus (.times (.input 4) 2) (.input 7)) 200))
def p46 : Expr := (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000))
def p47 : Expr := (.minus (.mul (.plus (.input 0) (.lit 500000)) (.input 0)) (.times (.input 9) 1000000))
def p48 : Expr := (.minus (.times (.minus (.mul (.plus (.input 0) (.lit 500000)) (.input 0)) (.times (.input 9) 1000000)) 77) (.times (.mul (.times (.input 0) 2) (.input 4)) 200))
def p49 : Expr := (.minus (.times (.minus (.input 4) (.input 7)) 400) (.times (.minus (.input 0) (.input 1)) 77))
def p50 : Expr := (.minus (.mul (.plus (.times (.minus (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000)) (.times (.input 8) 3249000000)) 4) (.times (.mul (.minus (.input 0) (.input 1)) (.plus (.input 1) (.input 0))) 3249)) (.minus (.lit 500000) (.input 0))) (.times (.mul (.minus (.input 0) (.input 1)) (.input 5)) 6498000000))
def p51 : Expr := (.minus (.plus (.minus (.plus (.times (.plus (.mul (.plus (.times (.plus (.times (.input 0) 2) (.lit 200000)) 1200000) (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0)))) (.input 6)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.plus (.mul (.minus (.lit 385000) (.times (.input 0) 2)) (.input 8)) (.mul (.minus (.lit 385000) (.times (.input 0) 2)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))))) 100) (.mul (.mul (.input 10) (.input 10)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 1)))) (.times (.mul (.times (.input 10) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 8))) 10000)) (.mul (.mul (.input 11) (.input 11)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))))) (.times (.mul (.times (.input 11) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 10000))
def p52 : Expr := (.minus (.plus (.minus (.plus (.times (.plus (.mul (.plus (.times (.plus (.times (.input 0) 2) (.lit 200000)) 1200000) (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0)))) (.input 6)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.plus (.mul (.minus (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) (.times (.input 0) 2)) (.input 8)) (.mul (.minus (.lit 385000) (.times (.input 0) 2)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))))) 100) (.mul (.mul (.input 10) (.input 10)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 1)))) (.times (.mul (.times (.input 10) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 8))) 10000)) (.mul (.mul (.input 11) (.input 11)) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))))) (.times (.mul (.times (.input 11) 2) (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 10000))
def p53 : Expr := (.minus (.plus (.minus (.plus (.times (.minus (.mul (.plus (.input 0) (.lit 500000)) (.plus (.times (.input 7) 30) (.input 1))) (.times (.input 4) 2000000)) 100000) (.times (.mul (.mul (.plus (.input 0) (.lit 500000)) (.input 0)) (.input 0)) 3)) (.times (.mul (.times (.input 0) 4) (.input 4)) 3000000)) (.times (.mul (.mul (.input 10) (.input 10)) (.plus (.input 0) (.lit 500000))) 30000)) (.times (.mul (.times (.input 10) 2) (.minus (.times (.plus (.times (.input 4) 2) (.times (.input 9) 2)) 1000000) (.mul (.plus (.input 0) (.lit 500000)) (.input 0)))) 300))
def p54 : Expr := (.minus (.plus (.minus (.plus (.plus (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.plus (.times (.mul (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000)) (.plus (.times (.input 4) 2) (.input 9))) 200) (.times (.mul (.times (.mul (.times (.input 0) 2) (.input 0)) 77) (.input 9)) 3249))) (.times (.mul (.input 0) (.minus (.mul (.plus (.times (.plus (.times (.input 0) 2) (.lit 200000)) 1200000) (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0)))) (.input 6)) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.times (.input 0) 2)) (.plus (.times (.input 5) 2) (.input 6))))) 649800)) (.times (.mul (.mul (.input 10) (.input 10)) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.input 1))) 6498)) (.times (.mul (.times (.input 10) 2) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.input 8))) 64980000)) (.times (.mul (.mul (.input 11) (.input 11)) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) 6498)) (.times (.mul (.times (.input 11) 2) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 64980000))
def p55 : Expr := (.minus (.times (.minus (.input 0) (.input 1)) 77) (.times (.minus (.input 4) (.input 7)) 400))
def p56 : Expr := (.minus (.input 1) (.input 0))
def p57 : Expr := (.minus (.mul (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000)) (.input 1)) (.times (.mul (.input 0) (.input 8)) 3249000000))
def p58 : Expr := (.minus (.plus (.mul (.mul (.minus (.times (.mul (.minus (.lit 500000) (.input 1)) (.input 1)) 3249) (.lit 212500000000000)) (.minus (.lit 500000) (.input 0))) (.minus (.lit 500000) (.input 0))) (.times (.mul (.mul (.input 5) (.minus (.lit 500000) (.input 1))) (.minus (.lit 500000) (.input 1))) 3249000000)) (.times (.mul (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 1))) (.input 8)) 3249000000))
def p59 : Expr := (.plus (.minus (.mul (.minus (.lit 440000) (.minus (.lit 500000) (.input 0))) (.input 1)) (.times (.input 7) 1000000)) (.times (.input 8) 1000000))
def p60 : Expr := (.plus (.minus (.mul (.minus (.lit 430000) (.minus (.lit 500000) (.input 0))) (.input 1)) (.times (.input 7) 1000000)) (.times (.input 8) 1000000))
def p61 : Expr := (.minus (.plus (.mul (.mul (.minus (.times (.plus (.times (.minus (.input 4) (.input 7)) 1000000) (.mul (.minus (.lit 500000) (.minus (.plus (.input 0) (.lit 500000)) (.input 1))) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) 3249) (.lit 212500000000000)) (.minus (.lit 500000) (.input 0))) (.minus (.lit 500000) (.input 0))) (.times (.mul (.mul (.input 5) (.minus (.lit 500000) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) (.minus (.lit 500000) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) 3249000000)) (.times (.mul (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8))) 3249000000))
def p62 : Expr := (.minus (.times (.input 1) 1000000) (.minus (.lit 500000000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))))
def p63 : Expr := (.minus (.mul (.plus (.minus (.mul (.times (.input 0) 2) (.input 1)) (.times (.input 7) 1000000)) (.times (.input 8) 1000000)) (.minus (.lit 500000) (.input 0))) (.times (.mul (.input 6) (.input 1)) 1000000))
def p64 : Expr := (.minus (.plus (.minus (.times (.mul (.minus (.lit 500000000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))) 3249) (.lit 212500000000000000000000000)) (.times (.mul (.mul (.input 3) (.input 3)) (.input 5)) 3249000000)) (.times (.mul (.mul (.input 8) (.input 2)) (.input 3)) 3249000000))
def p65 : Expr := (.plus (.minus (.minus (.plus (.minus (.times (.plus (.times (.minus (.input 4) (.input 5)) 1000000000000000000) (.mul (.minus (.times (.minus (.lit 500000) (.input 0)) 1000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))) (.minus (.lit 500000000000) (.minus (.times (.minus (.lit 500000) (.input 0)) 1000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3)))))) 3249) (.lit 212500000000000000000000000)) (.times (.mul (.mul (.input 5) (.input 3)) (.input 3)) 3249000000)) (.times (.mul (.input 6) (.minus (.lit 1000000) (.input 3))) 3249000000000000)) (.times (.mul (.input 2) (.input 7)) 3249000000000000)) (.times (.mul (.mul (.input 2) (.minus (.lit 1000000) (.input 3))) (.input 8)) 3249000000))
def p66 : Expr := (.minus (.mul (.input 2) (.input 1)) (.minus (.lit 500000000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3))))
def p67 : Expr := (.minus (.minus (.plus (.times (.minus (.input 4) (.input 5)) 1000000000000) (.mul (.input 0) (.minus (.times (.minus (.lit 500000) (.input 0)) 1000000) (.times (.mul (.minus (.lit 500000) (.input 0)) (.input 3)) 2)))) (.times (.mul (.input 6) (.minus (.lit 1000000) (.input 3))) 1000000)) (.times (.mul (.input 2) (.minus (.input 7) (.input 8))) 1000000))
def p68 : Expr := (.minus (.lit 0) (.minus (.mul (.input 2) (.input 1)) (.minus (.lit 500000000000) (.mul (.minus (.lit 500000) (.input 0)) (.input 3)))))
def p69 : Expr := (.minus (.lit 0) (.minus (.minus (.plus (.times (.minus (.input 4) (.input 5)) 1000000000000) (.mul (.input 0) (.minus (.times (.minus (.lit 500000) (.input 0)) 1000000) (.times (.mul (.minus (.lit 500000) (.input 0)) (.input 3)) 2)))) (.times (.mul (.input 6) (.minus (.lit 1000000) (.input 3))) 1000000)) (.times (.mul (.input 2) (.minus (.input 7) (.input 8))) 1000000)))
def p70 : Expr := (.minus (.times (.input 4) 200) (.times (.input 0) 77))
def p71 : Expr := (.minus (.mul (.input 0) (.minus (.lit 500000) (.input 0))) (.times (.input 5) 1000000))
def p72 : Expr := (.minus (.plus (.minus (.plus (.times (.plus (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.plus (.times (.mul (.mul (.minus (.lit 500000) (.input 0)) (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000))) (.plus (.times (.input 4) 2) (.input 9))) 2) (.times (.mul (.mul (.input 0) (.minus (.mul (.input 0) (.minus (.lit 500000) (.input 0))) (.times (.input 5) 1000000))) (.input 9)) 3249))) (.times (.mul (.mul (.input 0) (.minus (.lit 500000) (.input 0))) (.minus (.mul (.plus (.times (.plus (.times (.input 0) 2) (.lit 200000)) 1200000) (.mul (.minus (.lit 500000) (.input 0)) (.minus (.lit 500000) (.input 0)))) (.input 6)) (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.times (.input 0) 2)) (.plus (.times (.input 5) 2) (.input 6))))) 6498)) 50) (.times (.mul (.mul (.input 10) (.input 10)) (.mul (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.minus (.lit 500000) (.input 0))) (.input 1))) 3249)) (.times (.mul (.times (.input 10) 2) (.mul (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.minus (.lit 500000) (.input 0))) (.input 8))) 32490000)) (.times (.mul (.mul (.input 11) (.input 11)) (.mul (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.minus (.lit 500000) (.input 0))) (.minus (.plus (.input 0) (.lit 500000)) (.input 1)))) 3249)) (.times (.mul (.times (.input 11) 2) (.mul (.mul (.mul (.plus (.times (.input 0) 2) (.lit 200000)) (.input 0)) (.minus (.lit 500000) (.input 0))) (.minus (.plus (.times (.input 5) 2) (.input 6)) (.input 8)))) 32490000))
def p73 : Expr := (.mul (.minus (.times (.input 4) 200) (.times (.input 0) 77)) (.minus (.lit 0) (.lit 1)))
def p74 : Expr := (.minus (.mul (.minus (.times (.input 7) 1000000) (.mul (.input 0) (.input 1))) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.times (.mul (.plus (.times (.input 5) 2) (.input 6)) (.input 1)) 1000000))
def p75 : Expr := (.plus (.times (.mul (.plus (.plus (.minus (.plus (.times (.minus (.mul (.minus (.mul (.plus (.input 0) (.lit 500000)) (.plus (.times (.input 7) 30) (.input 1))) (.times (.input 4) 2000000)) (.input 1)) (.times (.mul (.times (.input 10) 2) (.mul (.input 7) (.input 1))) 3000)) 10) (.times (.mul (.mul (.input 10) (.input 10)) (.mul (.input 1) (.input 1))) 3)) (.times (.mul (.times (.plus (.input 11) (.input 12)) 2) (.mul (.minus (.times (.input 4) 2) (.input 7)) (.input 1))) 30000)) (.times (.mul (.mul (.input 11) (.input 11)) (.input 7)) 3000000)) (.times (.mul (.mul (.plus (.input 11) (.input 12)) (.plus (.input 11) (.input 12))) (.minus (.mul (.minus (.plus (.input 0) (.lit 500000)) (.input 1)) (.input 1)) (.times (.input 7) 1000000))) 3)) (.mul (.mul (.mul (.plus (.mul (.input 0) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.times (.plus (.times (.input 5) 2) (.input 6)) 1000000)) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.plus (.times (.input 0) 2) (.lit 200000))) (.input 0))) 1083) (.times (.mul (.mul (.times (.input 12) 2) (.input 7)) (.plus (.times (.mul (.plus (.plus (.mul (.mul (.mul (.minus (.times (.minus (.input 4) (.input 5)) 3249) (.lit 212500000)) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.plus (.times (.input 0) 2) (.lit 200000))) (.times (.mul (.mul (.plus (.times (.input 5) 2) (.input 6)) (.minus (.times (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000)) 2) (.times (.plus (.times (.input 5) 2) (.input 6)) 3))) (.plus (.times (.input 0) 2) (.lit 200000))) 812250000)) (.times (.mul (.mul (.input 6) (.plus (.times (.input 5) 2) (.input 6))) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) 3249000000)) (.input 0)) 1000000) (.mul (.mul (.mul (.plus (.mul (.input 0) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.times (.plus (.times (.input 5) 2) (.input 6)) 1000000)) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.plus (.times (.input 0) 2) (.lit 200000))) (.minus (.times (.plus (.times (.input 5) 1000000) (.mul (.input 0) (.minus (.lit 500000) (.input 0)))) 3249) (.lit 212500000000000))))) 10000))
def p76 : Expr := (.mul (.minus (.mul (.minus (.times (.input 7) 1000000) (.mul (.input 0) (.input 1))) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.times (.mul (.plus (.times (.input 5) 2) (.input 6)) (.input 1)) 1000000)) (.minus (.lit 0) (.lit 1)))
def p77 : Expr := (.minus (.mul (.minus (.input 1) (.input 0)) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.times (.plus (.times (.input 5) 2) (.input 6)) 1000000))
def p78 : Expr := (.minus (.mul (.input 1) (.plus (.plus (.mul (.mul (.mul (.minus (.times (.minus (.input 4) (.input 5)) 3249) (.lit 212500000)) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.plus (.times (.input 0) 2) (.lit 200000))) (.times (.mul (.mul (.plus (.times (.input 5) 2) (.input 6)) (.minus (.times (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000)) 2) (.times (.plus (.times (.input 5) 2) (.input 6)) 3))) (.plus (.times (.input 0) 2) (.lit 200000))) 812250000)) (.times (.mul (.mul (.input 6) (.plus (.times (.input 5) 2) (.input 6))) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) 3249000000))) (.times (.mul (.minus (.input 7) (.input 8)) (.mul (.mul (.plus (.mul (.input 0) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.times (.plus (.times (.input 5) 2) (.input 6)) 1000000)) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.plus (.times (.input 0) 2) (.lit 200000)))) 3249))
def p79 : Expr := (.mul (.minus (.mul (.minus (.input 1) (.input 0)) (.minus (.plus (.input 0) (.lit 500000)) (.lit 385000))) (.times (.plus (.times (.input 5) 2) (.input 6)) 1000000)) (.minus (.lit 0) (.lit 1)))

def formula : Nat → Expr
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | 7 => p7
  | 8 => p8
  | 9 => p9
  | 10 => p10
  | 11 => p11
  | 12 => p12
  | 13 => p13
  | 14 => p14
  | 15 => p15
  | 16 => p16
  | 17 => p17
  | 18 => p18
  | 19 => p19
  | 20 => p20
  | 21 => p21
  | 22 => p22
  | 23 => p23
  | 24 => p24
  | 25 => p25
  | 26 => p26
  | 27 => p27
  | 28 => p28
  | 29 => p29
  | 30 => p30
  | 31 => p31
  | 32 => p32
  | 33 => p33
  | 34 => p34
  | 35 => p35
  | 36 => p36
  | 37 => p37
  | 38 => p38
  | 39 => p39
  | 40 => p40
  | 41 => p41
  | 42 => p42
  | 43 => p43
  | 44 => p44
  | 45 => p45
  | 46 => p46
  | 47 => p47
  | 48 => p48
  | 49 => p49
  | 50 => p50
  | 51 => p51
  | 52 => p52
  | 53 => p53
  | 54 => p54
  | 55 => p55
  | 56 => p56
  | 57 => p57
  | 58 => p58
  | 59 => p59
  | 60 => p60
  | 61 => p61
  | 62 => p62
  | 63 => p63
  | 64 => p64
  | 65 => p65
  | 66 => p66
  | 67 => p67
  | 68 => p68
  | 69 => p69
  | 70 => p70
  | 71 => p71
  | 72 => p72
  | 73 => p73
  | 74 => p74
  | 75 => p75
  | 76 => p76
  | 77 => p77
  | 78 => p78
  | 79 => p79
  | _ => .lit 0


end BDH
