import Conjectures.LanglandsBridges.Assembly.Core.Levi
open Module
noncomputable section
namespace LiuAssembly
namespace ProperLevi
variable {k M N I Δ : Type} [Field k] [CharZero k] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [Group Δ] [Fintype Δ]
  {P : RootPairing I k M N} (b : P.Base) (J : Set I)
  (δ : Representation k Δ N)

def FixedCenter (J : Set I) (δ : Representation k Δ N) (P : RootPairing I k M N) (v : N) : Prop :=
  (∀ g, δ g v = v) ∧ ∀ i ∈ J, P.toLinearMap (P.root i) v = 0

def Stable : Prop :=
  ∀ g i, i ∈ b.support → ∃ j ∈ b.support, (i ∈ J ↔ j ∈ J) ∧
    ∀ v : N, P.toLinearMap (P.root i) (δ g v) = P.toLinearMap (P.root j) v

theorem omitted_direction (hj : J ⊂ (b.support : Set I)) (hd : Stable b J δ) :
    ∃ x : N, FixedCenter J δ P x ∧ ¬ FixedCenter (b.support : Set I) δ P x := by
  classical
  have li : LinearIndepOn k id (P.root '' (b.support : Set I)) :=
    LinearIndepOn.id_image b.linearIndepOn_root
  let E := li.extend (Set.subset_univ _)
  let B : Basis E k M := .mk (li.linearIndepOn_extend (Set.subset_univ _)) <| by
    simpa using li.span_extend_eq_span (Set.subset_univ _)
  let f : Dual k M := B.constr k (fun j => if j.val ∈ P.root '' J then (0 : k) else 1)
  obtain ⟨v,hv⟩ := P.toLinearMap.flip.toPerfPair.surjective f
  have h (i : I) (hi : i ∈ b.support) :
      P.toLinearMap (P.root i) v = if i ∈ J then 0 else 1 := by
    change P.toLinearMap.flip.toPerfPair v (P.root i) = _
    rw [hv]
    have hmem : P.root i ∈ E := li.subset_extend _ (Set.mem_image_of_mem _ hi)
    let z : E := ⟨P.root i,hmem⟩
    have he : B z = P.root i := by simp [B,z]
    have hit : (z.val ∈ P.root '' J) ↔ i ∈ J := P.root.injective.mem_set_image
    calc
      _ = f (B z) := congrArg f he.symm
      _ = _ := by simp only [f,Basis.constr_basis,hit]
  let x := ∑ g : Δ, δ g v
  have hx (g : Δ) : δ g x = x := by
    unfold x
    rw [map_sum]
    simpa only [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp] using
      (Equiv.sum_comp (Equiv.mulLeft g) (fun a : Δ => δ a v))
  have val (i : I) (hi : i ∈ b.support) :
      P.toLinearMap (P.root i) x = if i ∈ J then (0 : k) else Fintype.card Δ := by
    unfold x
    rw [map_sum]
    calc
      _ = ∑ _g : Δ, (if i ∈ J then (0 : k) else 1) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        obtain ⟨j,hj',hij,e⟩ := hd g i hi
        rw [e, h j hj',hij]
      _ = _ := by by_cases hi' : i ∈ J <;> simp [hi']
  obtain ⟨i,hi,hi'⟩ := Set.exists_of_ssubset hj
  refine ⟨x,⟨hx,fun j hJ => (val j (hj.1 hJ)).trans (if_pos hJ)⟩,fun h0 => ?_⟩
  have he := h0.2 i hi
  rw [val i hi, if_neg hi'] at he
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he
end ProperLevi
end LiuAssembly
#print axioms LiuAssembly.ProperLevi.omitted_direction
