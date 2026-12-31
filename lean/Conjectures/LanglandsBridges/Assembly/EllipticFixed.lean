import Conjectures.LanglandsBridges.Assembly.EllipticTuple
import Conjectures.LanglandsBridges.BridgeV2ExcursionDeterminantSeparator
namespace V1Assembly
open Conjectures.LanglandsBridges LiuJordan
set_option maxHeartbeats 3500000
variable {H Δ L V : Type} [Group H] [Group Δ] [Group L] {α : Δ →* MulAut H}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

structure ReducedAction (α : Δ →* MulAut H) (V : Type) [AddCommGroup V] [Module ℂ V] where
  ad : Representation ℂ (SemidirectProduct H Δ α) V
  exp : V → SemidirectProduct H Δ α
  connected : ∀ x, exp x ∈ neutral α
  powers : ∀ (n : ℕ) x, exp (n • x) = exp x ^ n
  fixed : ∀ g x, ad g x = x ↔ ∀ t : ℂ, exp (t • x) * g = g * exp (t • x)
  reduced : ∀ x, (∀ g, ad g x = x) → x = 0

def SplitAction (τ : Representation ℂ L V) : Prop :=
  let stable := fun U : Submodule ℂ V => ∀ w x, x ∈ U → τ w x ∈ U
  ∀ U, stable U → ∃ U', stable U' ∧ IsCompl U U'

omit [FiniteDimensional ℂ V] in
theorem ellipticFixed (ρ : L →* SemidirectProduct H Δ α) (he : Elliptic ρ)
    (A : ReducedAction α V) (x : V) (hx : ∀ w, A.ad (ρ w) x = x) : x = 0 := by
  classical
  obtain ⟨S,hS⟩ := he
  apply A.reduced
  intro g
  apply (A.fixed g x).mpr
  intro t
  let n := S.card.factorial
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos S.card).ne'
  let y := ((n : ℂ)⁻¹*t) • x
  have hy : A.exp (t • x) = A.exp y ^ n := by
    rw [← A.powers,← Nat.cast_smul_eq_nsmul ℂ,show (n : ℂ) • y = t • x by
      unfold y; rw [smul_smul,mul_inv_cancel_left₀ hn]]
  have mem : A.exp y ∈ neutral α ⊓ Subgroup.centralizer (Set.range ρ) := by
    refine ⟨A.connected _,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨w,rfl⟩
    exact ((A.fixed _ _).mp (hx w) _).symm
  choose u hu hd using fun j : ℕ => hS _ ((neutral α ⊓ Subgroup.centralizer (Set.range ρ)).pow_mem mem j)
  obtain ⟨i,hi,j,hj,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card+1)) (t := S) (f := u) (by simp) (fun i _ => hu i)
  have step (a b : ℕ) (hlt : a < b) (hb : b < S.card+1) (e : u a = u b) :
      A.exp y ^ n ∈ Subgroup.center _ := by
    have h : A.exp y ^ (b-a) ∈ Subgroup.center _ := by
      have ha := (hd a).2
      rw [e] at ha
      have z := (Subgroup.center _).mul_mem ((Subgroup.center _).inv_mem ha) (hd b).2
      rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at z
      rw [show b = a+(b-a) by omega,pow_add,inv_mul_cancel_left] at z
      exact z
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (show 0 < b-a by omega) (show b-a ≤ S.card by omega)
    unfold n
    rw [hk,pow_mul]
    exact (Subgroup.center _).pow_mem h _
  have h : A.exp y ^ n ∈ Subgroup.center _ := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact step i j a (Finset.mem_range.mp hj) eq
    · exact step j i a (Finset.mem_range.mp hi) eq.symm
  rw [hy]
  exact (Subgroup.mem_center_iff.mp h g).symm

theorem ellipticFull [Finite Δ] (Y : Realization (SemidirectProduct H Δ α))
    (ρ : L →* SemidirectProduct H Δ α) (T : MinimalSupport (centralFamily Y) ρ)
    (onto : ∀ δ, ∃ w, (ρ w).right = δ) (he : Elliptic ρ) :
    T.M = ⊤ ∧ ∀ P : StandardPosition T.M, coCentral P.b = ⊤ := by
  obtain ⟨s,hs⟩ := ellipticTuple Y ρ onto he
  obtain ⟨a,_,eq,_⟩ := geometricSupport T
  have top := eq.trans (hs a (fun w _ => eq ▸ T.contains ⟨w,rfl⟩))
  refine ⟨top,fun P => top_unique ?_⟩
  intro x _
  let y : SemidirectProduct H Δ α := ⟨P.g⁻¹*x*P.g,1⟩
  have h := (P.test y).mp (by rw [top]; trivial)
  change P.g * (P.g⁻¹*x*P.g) * (α 1 P.g)⁻¹ ∈ coCentral P.b at h
  simpa [← mul_assoc] using h
#print axioms ellipticFull
#print axioms ellipticFixed
end V1Assembly
