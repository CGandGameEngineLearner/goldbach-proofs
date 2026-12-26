import Mathlib
import Conjectures.MathEncyclopedia.ExactRank31.FactorsBase

section
open UniqueFactorizationMonoid NumberField
open scoped nonZeroDivisors Pointwise

namespace Conjectures.MathEncyclopedia.ExactRank31.BadKD

namespace P3
noncomputable section

theorem fact : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := fact

def Rk : ℤ := 10018596546544548468552
def Q1 : Ideal (𝓞 K) := P1 3 0
def Q2 : Ideal (𝓞 K) := P2A 3 0

theorem cert : ω₃' ^ 2 + ((2 : ℤ) : 𝓞 K) * ω₃' + ((2 : ℤ) : 𝓞 K) =
    ((3 : ℕ) : 𝓞 K) * (el (-1738677107596085111439003415206473526522606724350442680927179322627216513176) (-121401395086074147576739310198828051685891302571942) 690487037013409398487242105112938046019094) + hθ 0 * (el 2 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 3, n ^ 2 + ((2 : ℤ) : ZMod 3) * n + ((2 : ℤ) : ZMod 3) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 3 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 47) (h1 : (3 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (3 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 3) (R0 := 0) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P3

namespace P7
noncomputable section

theorem fact : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := fact

def Rk : ℤ := 56862088248359368260279
def Q1 : Ideal (𝓞 K) := P1 7 0
def Q2 : Ideal (𝓞 K) := P2A 7 0

theorem cert : ω₃' ^ 2 + ((3 : ℤ) : 𝓞 K) * ω₃' + ((5 : ℤ) : 𝓞 K) =
    ((7 : ℕ) : 𝓞 K) * (el (-745147323017331808123679898299019150115735895349904267455375900660235891575) (-52029169322603206104316844159128589353043408782818) 295923015862889737955992942944237593241829) + hθ 0 * (el 5 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 7, n ^ 2 + ((3 : ℤ) : ZMod 7) * n + ((5 : ℤ) : ZMod 7) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 7 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 27) (h1 : (7 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (7 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 7) (R0 := 0) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P7

namespace P11
noncomputable section

theorem fact : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := fact

def Rk : ℤ := 446660817805813049371257
def Q1 : Ideal (𝓞 K) := P1 11 6
def Q2 : Ideal (𝓞 K) := P2A 11 6

theorem cert : ω₃' ^ 2 + ((9 : ℤ) : 𝓞 K) * ω₃' + ((6 : ℤ) : 𝓞 K) =
    ((11 : ℕ) : 𝓞 K) * (el (-474184663839328282590902417555514400301387624653090483568203249708634858202) (-33109471387111131157292538494147528351110656876104) 188314646458202562321678885796584588751739) + hθ 6 * (el 3 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 11, n ^ 2 + ((9 : ℤ) : ZMod 11) * n + ((6 : ℤ) : ZMod 11) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 11 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 23) (h1 : (11 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (11 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 11) (R0 := 6) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P11

namespace P19
noncomputable section

theorem fact : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := fact

def Rk : ℤ := 77875718133799692457689
def Q1 : Ideal (𝓞 K) := P1 19 9
def Q2 : Ideal (𝓞 K) := P2A 19 9

theorem cert : ω₃' ^ 2 + ((1 : ℤ) : 𝓞 K) * ω₃' + ((14 : ℤ) : 𝓞 K) =
    ((19 : ℕ) : 𝓞 K) * (el (-274527964357276596543000539243127398924622114371122528567449366730613133672) (-19168641329380128564748312136657060792509153037676) 109024269002117273445354016596779691476699) + hθ 9 * (el 2 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 19, n ^ 2 + ((1 : ℤ) : ZMod 19) * n + ((14 : ℤ) : ZMod 19) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 19 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 18) (h1 : (19 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (19 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 19) (R0 := 9) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P19

namespace P23
noncomputable section

theorem fact : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := fact

def Rk : ℤ := 134788671377139418797704
def Q1 : Ideal (𝓞 K) := P1 23 18
def Q2 : Ideal (𝓞 K) := P2A 23 18

theorem cert : ω₃' ^ 2 + ((17 : ℤ) : 𝓞 K) * ω₃' + ((17 : ℤ) : 𝓞 K) =
    ((23 : ℕ) : 𝓞 K) * (el (-226783961618774481571572770457904296393141615407739165542109380739782110847) (-15834964576444454031748602564690031439265525518654) 90063526566966438966484373894564240007639) + hθ 18 * (el 12 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 23, n ^ 2 + ((17 : ℤ) : ZMod 23) * n + ((17 : ℤ) : ZMod 23) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 23 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 17) (h1 : (23 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (23 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 23) (R0 := 18) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P23

namespace P37
noncomputable section

theorem fact : Fact (Nat.Prime 37) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 37) := fact

def Rk : ℤ := 217449262574286488853484
def Q1 : Ideal (𝓞 K) := P1 37 24
def Q2 : Ideal (𝓞 K) := P2A 37 24

theorem cert : ω₃' ^ 2 + ((18 : ℤ) : 𝓞 K) * ω₃' + ((13 : ℤ) : 𝓞 K) =
    ((37 : ℕ) : 𝓞 K) * (el (-140973806756984814608759087511294338534027708921693929771934780618603493741) (-9843356358330336290005885564774953015193789727198) 55985435433519674789912950515729457214314) + hθ 24 * (el 25 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 37, n ^ 2 + ((18 : ℤ) : ZMod 37) * n + ((13 : ℤ) : ZMod 37) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 37 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 15) (h1 : (37 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (37 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 37) (R0 := 24) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P37

namespace P73
noncomputable section

theorem fact : Fact (Nat.Prime 73) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 73) := fact

def Rk : ℤ := 1397243922839841339471213
def Q1 : Ideal (𝓞 K) := P1 73 49
def Q2 : Ideal (𝓞 K) := P2A 73 49

theorem cert : ω₃' ^ 2 + ((1 : ℤ) : 𝓞 K) * ω₃' + ((10 : ℤ) : 𝓞 K) =
    ((73 : ℕ) : 𝓞 K) * (el (-71452472047276682876705436167827522972061034172922652800915680578653061328) (-4989098428194827982605720956716544395184839183734) 28376179603290791488833785056584936204857) + hθ 49 * (el 44 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 73, n ^ 2 + ((1 : ℤ) : ZMod 73) * n + ((10 : ℤ) : ZMod 73) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 73 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 13) (h1 : (73 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (73 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 73) (R0 := 49) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P73

namespace P131
noncomputable section

theorem fact : Fact (Nat.Prime 131) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 131) := fact

def Rk : ℤ := 7168513860778305822464106
def Q1 : Ideal (𝓞 K) := P1 131 111
def Q2 : Ideal (𝓞 K) := P2A 131 111

theorem cert : ω₃' ^ 2 + ((73 : ℤ) : 𝓞 K) * ω₃' + ((94 : ℤ) : 𝓞 K) =
    ((131 : ℕ) : 𝓞 K) * (el (-39817022171364914144566703988662827619400269803094428390241868037417477772) (-2780184620291774371986392645015660111230250719797) 15812680236948301608831182263880469272323) + hθ 111 * (el 71 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 131, n ^ 2 + ((73 : ℤ) : ZMod 131) * n + ((94 : ℤ) : ZMod 131) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 131 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 12) (h1 : (131 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (131 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 131) (R0 := 111) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P131

namespace P167
noncomputable section

theorem fact : Fact (Nat.Prime 167) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 167) := fact

def Rk : ℤ := 2340718269980589068885609
def Q1 : Ideal (𝓞 K) := P1 167 73
def Q2 : Ideal (𝓞 K) := P2A 167 73

theorem cert : ω₃' ^ 2 + ((91 : ℤ) : 𝓞 K) * ω₃' + ((129 : ℤ) : 𝓞 K) =
    ((167 : ℕ) : 𝓞 K) * (el (-31233716310756596745725545271386266987909616224922248159983607490628756655) (-2180863384779775106168968186390410098276327646962) 12403958748743879389646316657136345133293) + hθ 73 * (el 36 0 0) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, hθ, cA4, map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, algebraMap_θ', algebraMap_ω₃', ω₃]
  push_cast; linear_combination ((10492104532154515285097/72139971192940784077201220467556811731962429440 : K) + (1/98471060678364170265379665938215048014128716185600 : K) * θ) * θ_rel

theorem irr : ∀ n : ZMod 167, n ^ 2 + ((91 : ℤ) : ZMod 167) * n + ((129 : ℤ) : ZMod 167) ≠ 0 := by
  decide +kernel

theorem dec : TwoPrimes 167 Q1 Q2 1 2 1 1 :=
  twoPrimes_A (by norm_num [gI, cA4, cA6]) (by norm_num [gI, cA4, cA6]) cert irr

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 11) (h1 : (167 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (167 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 167) (R0 := 73) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P167

namespace P2
noncomputable section

theorem fact : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 2) := fact

def Rk : ℤ := 6680238314512300629027
private def π : 𝓞 K := el (-9590700892604073318720) (-6993028655464313166093) 9690682198805062169715
def Q1 : Ideal (𝓞 K) := P1 2 1
def Q2 : Ideal (𝓞 K) := Ideal.span {((2 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((1024 : ℤ) : 𝓞 K) * π = (θ' - ((35 : ℤ) : 𝓞 K)) * (θ' - ((492 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((1 : ℤ) : 𝓞 K)) * π ^ 2 = ((2 : ℕ) : 𝓞 K) * (el (-351523799170901443322145949527128325209214190602190913653350713527045153588179031356406300637325508187691180315095571480860407307445204292977245612473641709584975) 201480154893484727296417337827716755855099435365139784866665259496880881501735804913947474793807497744278261901404990979539143200 (-169698478671596349008925173837653851662685101894219132376278577947557658202101716324673051106989060558726130667294270620)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((20555644225817083652508762176252556301867322902653588194515588031523/1048576 : K) + (-265/262144 : K) * θ + (1/1048576 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 2 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 30 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 73) (h1 : (2 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (2 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 2) (R0 := 1) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P2

namespace P13
noncomputable section

theorem fact : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := fact

def Rk : ℤ := 37775972154450046602319
private def π : 𝓞 K := el (-58111702449861367326720) (-42371960610624004035978) 58717506340688660720640
def Q1 : Ideal (𝓞 K) := P1 13 0
def Q2 : Ideal (𝓞 K) := Ideal.span {((13 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((169 : ℤ) : 𝓞 K) * π = (θ' - ((117 : ℤ) : 𝓞 K)) * (θ' - ((1460 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((0 : ℤ) : 𝓞 K)) * π ^ 2 = ((13 : ℕ) : 𝓞 K) * (el (-1985490807741741168473213937086657226150651798578927905858585661890614175480305067132978018276951040534426077753397838984532709976891982985560229801542992093898800) 1138008284010690432674831501967845145516272419297105780587717302329949924407863511056854671119661362478877203304879746792060808100 (-958497746909033099241745592199183938792066287367577337062729458358077790263773846461580131895683436923011373523459584000)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((9356233147845736755807356475308400683599145608854614562820023012/13 : K) + (-243/2197 : K) * θ + (1/28561 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 13 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 6 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 21) (h1 : (13 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (13 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 13) (R0 := 0) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P13

namespace P29
noncomputable section

theorem fact : Fact (Nat.Prime 29) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 29) := fact

def Rk : ℤ := 214835449309554310529069
private def π : 𝓞 K := el (-338650955656088657875148) (-246926253213636437313074) 342181330054358057303040
def Q1 : Ideal (𝓞 K) := P1 29 17
def Q2 : Ideal (𝓞 K) := Ideal.span {((29 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((29 : ℤ) : 𝓞 K) * π = (θ' - ((17 : ℤ) : 𝓞 K)) * (θ' - ((424 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((17 : ℤ) : 𝓞 K)) * π ^ 2 = ((29 : ℕ) : 𝓞 K) * (el (-30226693939023916670053098624081193221089587857221119314033037530974273084772634778740983109639702554867382389502875925716665399453976536822189485811724501366775792) 17324798466324215130556243095660595155918206123056935215305563313563404415993879313634420616455458700751399719483867405227953807944 (-14591967852027374083265629839843848849987827341341718289661352637423990132312463833158248237594353182336508401320531558400)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((20555644225817083652508762176252556301867322902653588194515587941411/841 : K) + (-904/841 : K) * θ + (1/841 : K) * θ ^ 2) * θ_rel

theorem dec : TwoPrimes 29 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4])
    (not_sq_dvd_norm_of_mul 3 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])) ident

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (29 : ℤ) ^ j ∣ A + B * Rk)
    (h2 : ¬ (29 : ℤ) ^ (j + 1) ∣ A + B * Rk) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 29) (R0 := 17) (by have h := dec.norm1; rwa [pow_one] at h)
    (by norm_num [gI', cA4]) (by norm_num [gI, cA4, cA6]) (by norm_num [Rk])
    (by norm_num [gI, cA4, cA6, Rk]) A B hj h1 h2

end
end P29

namespace P41
noncomputable section

theorem fact : Fact (Nat.Prime 41) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 41) := fact

def Rk1 : ℤ := 26134391213953152875053127
def Rk2 : ℤ := 44505131865286232454052272
def Rk3 : ℤ := 56878538750066723363759878
private def πa : 𝓞 K := el (-239533602781135879958682) (-174655154712084309319026) 242030696867716674677760
private def πb : 𝓞 K := el (-239533602781135879958248) (-174655154712084309319033) 242030696867716674677760
def Q1 : Ideal (𝓞 K) := Ideal.span {((41 : ℕ) : 𝓞 K), πa}
def Q2 : Ideal (𝓞 K) := Ideal.span {((41 : ℕ) : 𝓞 K), πb}
def Q3 : Ideal (𝓞 K) := P1 41 21

theorem pia_mul : ((41 : ℤ) : 𝓞 K) * πa = (θ' - ((62 : ℤ) : 𝓞 K)) * (θ' - ((1299 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pib_mul : ((41 : ℤ) : 𝓞 K) * πb = (θ' - ((62 : ℤ) : 𝓞 K)) * (θ' - ((1586 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pi_sub : πa - πb = ((7 : ℤ) : 𝓞 K) * (θ' - ((62 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem ident : (θ' - ((21 : ℤ) : 𝓞 K)) * πa * πb = ((41 : ℕ) : 𝓞 K) * (el (-10696287611596673055613311216359545297792457425890017250909763842893144357813482214189439856008631270773341814129951430154473235031390084315218799642552716964025416) 6130707763891720706593581243164531572832025391991482040765947901325849214543758791289769083883650444960266525617173837392887927992 (-5163643939337729088619803052253831325623549598859591857350546059946620519164618593426575918404070078402597733250854154240)) := by
  apply RingOfIntegers.coe_injective
  simp only [πa, πb, coe_el, map_sub, map_mul, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((20555644225817083652508762176252556301867322902653588194515590213162/1681 : K) + (-3035/1681 : K) * θ + (1/1681 : K) * θ ^ 2) * θ_rel

theorem dec : ThreePrimes 41 Q1 Q2 Q3 :=
  (threePrimes_of_double (p := 41) (R0 := 21) (a0 := 62) (c := 7)
    (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) (by norm_num)
    (not_sq_dvd_norm_of_mul 3 pia_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    (not_sq_dvd_norm_of_mul 3 pib_mul (by norm_num) (by norm_num [gI, cA4, cA6]))
    pi_sub (by norm_num) ident).rot

theorem mult_Q1 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (41 : ℤ) ^ j ∣ A + B * Rk1)
    (h2 : ¬ (41 : ℤ) ^ (j + 1) ∣ A + B * Rk1) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm1 dec.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 1) (R0 := 21) (a0 := 62) (Rb := 1586) (R := Rk1) (k := 16)
      dec (right_mem_span_pair _ _) (by norm_num) (by convert pib_mul using 1; norm_num)
      (by norm_num [Rk1]) (by norm_num [Rk1]) (by norm_num [gI, cA4, cA6, Rk1])) A B hj h1 h2

theorem mult_Q2 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (41 : ℤ) ^ j ∣ A + B * Rk2)
    (h2 : ¬ (41 : ℤ) ^ (j + 1) ∣ A + B * Rk2) :
    multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear dec.norm2 dec.rot.natCast_notMem_sq1
    (sub_mem_pow_of_double (m := 1) (R0 := 21) (a0 := 62) (Rb := 1299) (R := Rk2) (k := 16)
      dec.swap12 (right_mem_span_pair _ _) (by norm_num) (by convert pia_mul using 1; norm_num)
      (by norm_num [Rk2]) (by norm_num [Rk2]) (by norm_num [gI, cA4, cA6, Rk2])) A B hj h1 h2

theorem mult_Q3 (A B : ℤ) {j : ℕ} (hj : j < 16) (h1 : (41 : ℤ) ^ j ∣ A + B * Rk3)
    (h2 : ¬ (41 : ℤ) ^ (j + 1) ∣ A + B * Rk3) :
    multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_P1 (p := 41) (R0 := 21) dec.norm3 (by norm_num [gI', cA4])
    (by norm_num [gI, cA4, cA6]) (by norm_num [Rk3]) (by norm_num [gI, cA4, cA6, Rk3]) A B hj h1 h2

end
end P41

namespace P5
noncomputable section

theorem fact : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := fact

private def π : 𝓞 K := el (-1964175542805314215677300) (-1432172268639091336415741) 1984651714315276732357632
def Q : Ideal (𝓞 K) := Ideal.span {((5 : ℕ) : 𝓞 K), π}

theorem pi_mul : ((5 : ℤ) : 𝓞 K) * π = (θ' - ((0 : ℤ) : 𝓞 K)) * (θ' - ((0 : ℤ) : 𝓞 K)) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_sub, map_mul, map_intCast, algebraMap_θ', ω₃]
  push_cast; ring

theorem pi_cube : π ^ 3 = ((5 : ℕ) : 𝓞 K) * (el 2057913340326486796897541654385195678620154716272388330692785163196499212151176176232539892112974166064672165975804983796957006620262067411083580685403541838412022844498423660749089773699499901925996 (-2359036287973471428561913254802831225925253336539546565200594421068573686172593561490894011035794157606709051051856709354101883210155539116684060899543673811867945057) 6708670709701481089846910178730275709399671369575393667064487663870267986222335800269791061186805253467144399611548063090536214260294647870201621414982839296) := by
  apply RingOfIntegers.coe_injective
  simp only [π, coe_el, map_mul, map_pow, map_natCast, ω₃]
  push_cast; linear_combination ((-1434542902922909028497559907588911421829581165066921245061462806173129926275053052125341601760221029/5 : K) + (822225769032683346100350487050102252074692916106143527780623508521/5 : K) * θ + (-1/25 : K) * θ ^ 2 + (1/125 : K) * θ ^ 3) * θ_rel

theorem norm_pi : ¬ ((5 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ π :=
  not_sq_dvd_norm_of_mul 3 pi_mul (by norm_num) (by norm_num [gI, cA4, cA6])

theorem Q_pow_three_le : Q ^ 3 ≤ Ideal.span {((5 : ℕ) : 𝓞 K)} := by
  have h5 : ((5 : ℕ) : 𝓞 K) ∈ Ideal.span {((5 : ℕ) : 𝓞 K)} := Ideal.mem_span_singleton_self _
  have hπ3 : π * (π * π) ∈ Ideal.span {((5 : ℕ) : 𝓞 K)} := by
    rw [← pow_three, pi_cube]; exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  have hgen : Q * Q * Q ≤ Ideal.span {((5 : ℕ) : 𝓞 K)} := by
    rw [Q, Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h5)
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h5)
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h5)
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h5)
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h5)
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h5)
    · exact Ideal.mul_mem_left _ _ h5
    · show π * π * π ∈ Ideal.span {((5 : ℕ) : 𝓞 K)}; rw [mul_assoc]; exact hπ3
  simpa only [pow_three, mul_assoc] using hgen

theorem absNorm_Q : Ideal.absNorm Q = 5 := by
  have hN5 : Ideal.absNorm (Ideal.span {((5 : ℕ) : 𝓞 K)}) = 5 ^ 3 := by
    rw [Ideal.absNorm_span_singleton, show (((5 : ℕ) : 𝓞 K)) = ((5 : ℤ) : 𝓞 K) by norm_cast,
      norm_intCast]; norm_num
  have hdvd1 : Ideal.absNorm Q ∣ 5 ^ 3 := by
    rw [← hN5]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (left_mem_span_pair _ _))
  have hdvd2 : 5 ^ 3 ∣ Ideal.absNorm Q ^ 3 := by
    rw [← hN5, ← map_pow]
    exact Ideal.absNorm_dvd_absNorm_of_le Q_pow_three_le
  have h5dvd : 5 ∣ Ideal.absNorm Q :=
    Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) (dvd_trans (dvd_pow_self 5 (by norm_num : 3 ≠ 0)) hdvd2)
  have hNpi : Ideal.absNorm Q ∣ (Algebra.norm ℤ π).natAbs := by
    rw [← Ideal.absNorm_span_singleton]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (right_mem_span_pair _ _))
  have hnot25 : ¬ 5 ^ 2 ∣ Ideal.absNorm Q := by
    intro h25
    exact norm_pi (Int.natCast_dvd.mpr (dvd_trans h25 hNpi))
  obtain ⟨k, _, heq⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hdvd1
  have hk1 : k = 1 := by
    by_contra hne
    have : k = 0 ∨ 2 ≤ k := by omega
    rcases this with rfl | h2
    · rw [heq, pow_zero] at h5dvd; norm_num at h5dvd
    · exact hnot25 (by rw [heq]; exact pow_dvd_pow 5 h2)
  rw [heq, hk1, pow_one]

theorem prime_Q : Q.IsPrime := isPrime_of_absNorm absNorm_Q

theorem span_eq : Ideal.span {((5 : ℕ) : 𝓞 K)} = Q ^ 3 := by
  have hN5 : Ideal.absNorm (Ideal.span {((5 : ℕ) : 𝓞 K)}) = 5 ^ 3 := by
    rw [Ideal.absNorm_span_singleton, show (((5 : ℕ) : 𝓞 K)) = ((5 : ℤ) : 𝓞 K) by norm_cast,
      norm_intCast]; norm_num
  have h5ne : Ideal.span {((5 : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; norm_num
  exact (eq_of_le_of_absNorm_dvd h5ne Q_pow_three_le
    (show Ideal.absNorm (Q ^ 3) ∣ Ideal.absNorm (Ideal.span {((5 : ℕ) : 𝓞 K)}) by
      rw [map_pow, absNorm_Q, hN5])).symm

theorem complete (P : Ideal (𝓞 K)) [hP : P.IsPrime] (h5 : ((5 : ℕ) : 𝓞 K) ∈ P) : P = Q := by
  have hle : Q ^ 3 ≤ P := by
    rw [← span_eq]; exact (Ideal.span_singleton_le_iff_mem _).2 h5
  have hQP : Q ≤ P := hP.le_of_pow_le hle
  have hmax : Q.IsMaximal := prime_Q.isMaximal (ne_bot_of_absNorm absNorm_Q)
  exact (hmax.eq_of_le hP.ne_top hQP).symm

theorem idealClass_Q_cube : idealClass Q ^ 3 = 1 := by
  rw [← idealClass_pow (ne_bot_of_absNorm absNorm_Q), ← span_eq, idealClass_span_singleton]

end
end P5

namespace P7547
noncomputable section

theorem fact : Fact (Nat.Prime 7547) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7547) := fact

def Q1 : Ideal (𝓞 K) := P1 7547 1249
def Q2 : Ideal (𝓞 K) := Ideal.span {((7547 : ℕ) : 𝓞 K), θ' - ((6920 : ℤ) : 𝓞 K)}

theorem ident : (θ' - ((1249 : ℤ) : 𝓞 K)) * (θ' - ((6920 : ℤ) : 𝓞 K)) ^ 2 = ((7547 : ℕ) : 𝓞 K) * (el (-4752030286613584962559824789946015633933651908816285416578085017724291683504832589338085476450600) 2723684142813976898437625834934749741880934006064367353607386890 (-19846517143152767323576320)) := by
  apply RingOfIntegers.coe_injective
  simp only [coe_el, map_sub, map_mul, map_pow, map_intCast, map_natCast, algebraMap_θ', ω₃]
  push_cast; linear_combination ((1 : K)) * θ_rel

theorem norm_pi : ¬ ((7547 : ℕ) : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - ((6920 : ℤ) : 𝓞 K)) := by
  rw [norm_sub, dvd_neg]; norm_num [gI, cA4, cA6]

theorem dec : TwoPrimes 7547 Q1 Q2 1 1 1 2 :=
  twoPrimes_R (by norm_num [gI, cA4, cA6]) (by norm_num [gI', cA4]) norm_pi ident

theorem sq_7547 : ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    Ideal.span {((7547 : ℕ) : 𝓞 K)} = primeAbove θ' 7547 1249 * J ^ 2 :=
  ⟨Q2, dec.ne_bot2, by have h := dec.span_eq; rwa [pow_one] at h⟩

end
end P7547

end Conjectures.MathEncyclopedia.ExactRank31.BadKD
end
