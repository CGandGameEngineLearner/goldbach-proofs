
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.TreeCounts
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.EllipticEmbedding
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace RankOne
open LanglandsGroups.EndoscopyLGroup.Tree Finset

def spec : Spectrum ℂˣ where
  regular := Algebra.adjoin ℂ {fun z : ℂˣ => (z : ℂ), fun z : ℂˣ => (↑(z⁻¹) : ℂ)}
  moves := {Inv.inv}

abbrev Hecke := Satake spec

def orbitSum (m : ℕ) : Hecke := by
  refine ⟨fun z => (z : ℂ)^m + (↑(z⁻¹) : ℂ)^m, ?_, ?_⟩
  · have h : (fun z : ℂˣ => (z : ℂ)) ∈ spec.regular :=
      Algebra.subset_adjoin (Or.inl rfl)
    have j : (fun z : ℂˣ => (↑(z⁻¹) : ℂ)) ∈ spec.regular :=
      Algebra.subset_adjoin (Or.inr rfl)
    exact spec.regular.add_mem (spec.regular.pow_mem h m) (spec.regular.pow_mem j m)
  · intro w hw z
    change w = Inv.inv at hw
    subst w
    simp [add_comm]

def interval : ℕ → Hecke
  | 0 => 1
  | m+1 => interval m + orbitSum (m+1)

/-- The normalized Satake transform of the radius 2m double coset.
Endpoints of the horosphere have coefficient q^m, interior q^m-q^(m-1). -/
def basis (q : ℕ) : ℕ → Hecke
  | 0 => 1
  | m+1 => (q:Hecke)^(m+1) * orbitSum (m+1) +
      ((q:Hecke)^(m+1) - (q:Hecke)^m) * interval m

/-- k steps toward the chosen end, then a turn, then the remaining
steps away from it. The first step after a genuine turn has q-1 choices. -/
def paths (q r j : ℕ) : ℕ :=
  if j = 0 then q^r else if j = r then 1 else (q-1)*q^(r-j-1)

theorem horosphere (q m j : ℕ) (hq : 1 ≤ q) (hj : j ≤ 2*(m+1)) :
    (paths q (2*(m+1)) j : ℤ) * (q:ℤ)^j =
      (q:ℤ)^(m+1) * (if j = 0 ∨ j = 2*(m+1) then (q:ℤ)^(m+1)
        else (q:ℤ)^(m+1) - (q:ℤ)^m) := by
  by_cases a : j = 0
  · simp [a,paths,two_mul,pow_add]
  by_cases b : j = 2*(m+1)
  · simp [paths,b,two_mul,pow_add]
  simp only [paths,a,b,↓reduceIte,or_self,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hq,
    Nat.cast_one]
  rw [mul_assoc,← pow_add, show 2*(m+1)-j-1+j = m+(m+1) by omega, pow_add, pow_succ]
  ring

/-- H(F)=H(O), hence the spherical algebra of the elliptic torus is ℂ. -/
def transfer : Hecke →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : ℂˣ => ℂ) (-1)).comp (Satake spec).val

theorem source_of_sign (f : Hecke) (φ : EllipticTorus.PGL₂ → ℂ)
    (hc : ∀ x y, φ (x*y) = φ (y*x)) (ht : ∀ t, φ (EllipticTorus.embed t) = f.val t)
    (z : ℂˣ) : φ (EllipticTorus.xi.hom ⟨z,-1⟩).left = transfer f :=
  (EllipticTorus.restrict_class φ hc z).trans (ht _)

theorem sign_orbit (m : ℕ) : transfer (orbitSum m) = 2*(-1:ℂ)^m := by
  change ((↑(-1 : ℂˣ) : ℂ)^m + (↑((-1 : ℂˣ)⁻¹) : ℂ)^m) = _
  simp [two_mul]

theorem sign_interval (m : ℕ) : transfer (interval m) = (-1:ℂ)^m := by
  induction m with
  | zero => simp [interval]
  | succ m ih =>
    rw [interval,map_add,ih,sign_orbit,pow_succ]
    ring

theorem sign_basis (q m : ℕ) :
    transfer (basis q (m+1)) = (-1:ℂ)^(m+1) * (q+1) * (q:ℂ)^m := by
  simp only [basis,map_add,map_mul,map_pow,map_natCast,map_sub,sign_interval,sign_orbit,pow_succ]
  ring

theorem comparison (q k m : ℕ) :
    (twisted q k m : ℂ) = (-(q:ℂ))^k * transfer (basis q m) := by
  cases m with
  | zero => simp [twisted_unit, basis]
  | succ m => rw [twisted_shell,sign_basis]; push_cast; rfl

def delta (q k : ℕ) : ℂ := ((-(q:ℂ))^k)⁻¹

theorem factor (q k : ℕ) : delta q k = (-1:ℂ)^k / (q:ℂ)^k := by
  rw [delta,neg_eq_neg_one_mul (q:ℂ), mul_pow, mul_inv, div_eq_mul_inv, ← inv_pow]
  simp

theorem fundamental_lemma {q : ℕ} (hq : 1 < q) (k m : ℕ) :
    delta q k * (twisted q k m : ℂ) = transfer (basis q m) := by
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [comparison,delta,inv_mul_cancel_left₀ (pow_ne_zero _ (neg_ne_zero.mpr h))]

theorem spherical {q : ℕ} (hq : 1 < q) (k : ℕ) (S : Finset ℕ) (f : ℕ → ℂ) :
    delta q k * (∑ m ∈ S, f m * (twisted q k m : ℂ)) =
      transfer (∑ m ∈ S, f m • basis q m) := by
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro m _
  rw [mul_left_comm, fundamental_lemma hq, map_smul, smul_eq_mul]

open Local
variable {F : Type} [Field F] {E : UnramifiedQuad F}

def integral {q : ℕ} (D : Digits E q) (z : RegularElement E) (m c : ℕ) :=
  ∑ r ∈ range (z.k+m+1), level D z m c r

theorem labesse_langlands {q : ℕ} (hq : 1 < q) (D : Digits E q)
    (z : RegularElement E) (m : ℕ) :
    delta q z.k * ((integral D z m 0 : ℂ) - integral D z m 1) = transfer (basis q m) := by
  rw [integral, integral, Tree.count, Tree.count, ← Int.cast_sub]
  exact fundamental_lemma hq z.k m

end RankOne

end LanglandsGroups.EndoscopyLGroup
