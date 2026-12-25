import Mathlib
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block00
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block01
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block02
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block03
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block04
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block05
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block06
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block07
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block08
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block09
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block10
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block11
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block12
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block13
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block14
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block15
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block16
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block17
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block18
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block19
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block20
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block21
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block22
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block23
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block24
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block25
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block26
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block27
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block28
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block29
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block30
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block31
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block32
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block33
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block34
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block35
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block36
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block37
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block38
import Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3.Block39

/- The counterexample is due to Ryan Opatka. See Verifier for source credits.
   Each part verifies one half-open interval directly in the kernel. -/
namespace Sum37581

def complete : Span 1 37581 :=
  (Span.merge (Span.merge (Span.merge (Span.merge (Span.merge (Span.merge part00 part01) (Span.merge part02 part03)) (Span.merge (Span.merge part04 part05) (Span.merge part06 part07))) (Span.merge (Span.merge (Span.merge part08 part09) (Span.merge part10 part11)) (Span.merge (Span.merge part12 part13) (Span.merge part14 part15)))) (Span.merge (Span.merge (Span.merge (Span.merge part16 part17) (Span.merge part18 part19)) (Span.merge (Span.merge part20 part21) (Span.merge part22 part23))) (Span.merge (Span.merge (Span.merge part24 part25) (Span.merge part26 part27)) (Span.merge (Span.merge part28 part29) (Span.merge part30 part31))))) (Span.merge (Span.merge (Span.merge part32 part33) (Span.merge part34 part35)) (Span.merge (Span.merge part36 part37) (Span.merge part38 part39))))

end Sum37581

theorem Conjectures.Cuts.Refute9d3b70abb621a0e4791d6de3 : ¬ (∀ n : ℕ, n > 5 → ∃ k : ℕ, 0 < k ∧ k < n ∧ 2 ∣ Nat.totient k ∧ 2 ∣ Nat.totient (n - k) ∧ Nat.Prime (2 ^ (Nat.totient k / 2) + 3 ^ (Nat.totient (n - k) / 2))) := by
  intro claim
  obtain ⟨k, hk, hkn, heven, heven', hprime⟩ := claim 37581 (by norm_num)
  exact Sum37581.complete.valid k hk hkn _ _
    (Nat.mul_div_cancel' heven).symm (Nat.mul_div_cancel' heven').symm hprime
