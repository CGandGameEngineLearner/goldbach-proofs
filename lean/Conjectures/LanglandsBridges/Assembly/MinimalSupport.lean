import Conjectures.LanglandsBridges.Assembly.JointGlobal
open LiuJordan
namespace V1Assembly
noncomputable section
set_option maxHeartbeats 2600000

theorem Twisted.reverse {H : Type} [Group H] {φ : MulAut H} {x y : H}
    (h : Twisted φ x y) : Twisted φ y x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u⁻¹,by rw [map_inv,inv_inv]; group⟩

variable {B L : Type} [Group B] [Group L]

structure LeviFamily (Y : Realization B) where
  allowed : Set (Subgroup B)
  whole : ⊤ ∈ allowed
  dim : Subgroup B → ℕ
  strict : ∀ M ∈ allowed, ∀ N ∈ allowed, M < N → dim M < dim N
  closed : ∀ M ∈ allowed, Closed (M.map Y.ι)

theorem closedPart {Y : Realization B} {M : Subgroup B}
    (hc : Closed (M.map Y.ι)) {x : B} (hx : x ∈ M) : Y.part x ∈ M := by
  obtain ⟨s,u,comm,e,hs,hu⟩ := split _ hc ⟨Y.ι x,⟨x,hx,rfl⟩⟩
  obtain ⟨y,hy,hey⟩ := s.property
  obtain ⟨v,c,h,hs',hv⟩ := Y.factors x
  have eq : s.val = Y.ι (Y.part x) :=
    (LiuJordan.unique c hs' hv (congrArg Subtype.val comm.eq) hs hu
      ((congrArg Subtype.val e).symm.trans h)).1
  exact (Y.faithful (hey.trans eq)) ▸ hy

structure MinimalSupport {Y : Realization B} (A : LeviFamily Y) (ρ : L →* B) where
  M : Subgroup B
  member : M ∈ A.allowed
  contains : ρ.range ≤ M
  minimal : ∀ N ∈ A.allowed, N < M → ∃ w, ρ w ∉ N

namespace MinimalSupport
variable {Y : Realization B} (A : LeviFamily Y) (ρ : L →* B)

theorem existsSupport : Nonempty (MinimalSupport A ρ) := by
  classical
  have ex : ∃ n : ℕ, ∃ M ∈ A.allowed, ρ.range ≤ M ∧ A.dim M = n :=
    ⟨_,⊤,A.whole,le_top,rfl⟩
  obtain ⟨M,hM,hρ,hd⟩ := Nat.find_spec ex
  refine ⟨⟨M,hM,hρ,?_⟩⟩
  intro N hN hlt
  by_contra! h
  have sub : ρ.range ≤ N := by rintro _ ⟨x,rfl⟩; exact h x
  exact Nat.not_lt_of_ge (Nat.find_min' ex ⟨N,hN,sub,rfl⟩)
    ((A.strict _ hN _ hM hlt).trans_eq hd)

variable {A ρ} (S : MinimalSupport A ρ)
def parameter : L →* S.M := ρ.codRestrict S.M (fun w => S.contains ⟨w,rfl⟩)
def ss (w : L) : S.M := ⟨Y.part (ρ w),closedPart (A.closed _ S.member) (S.contains ⟨w,rfl⟩)⟩

theorem exactKernel : S.parameter.ker = ρ.ker := by
  ext w
  change S.parameter w = 1 ↔ ρ w = 1
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem semi (w : L) : Semi (Y.ι (S.ss w).val) := by
  obtain ⟨_,_,_,h,_⟩ := Y.factors (ρ w)
  exact h
end MinimalSupport
#print axioms closedPart
#print axioms MinimalSupport.existsSupport
#print axioms MinimalSupport.exactKernel
#print axioms MinimalSupport.semi
end
end V1Assembly
