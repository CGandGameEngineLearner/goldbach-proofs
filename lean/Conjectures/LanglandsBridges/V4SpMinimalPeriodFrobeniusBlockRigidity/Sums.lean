import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.EquivMat
import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Dual
namespace MF
variable {k H L J : Type} [Field k] [Fintype L] [Fintype J]

private theorem ssGen (s : H → Matrix J J k)
    (gen : ∀ W : Submodule k (J → k),
      (∀ (A : Type) [Fintype A] (r : H → Matrix A A k), SS r →
        ∀ e : (A → k) →ₗ[k] (J → k),
          (∀ g x, (s g).mulVec (e x) = e ((r g).mulVec x)) → ∀ x, e x ∈ W) → W = ⊤) : SS s := by
  let st (W : Submodule k (J → k)) := ∀ g, ∀ x ∈ W, (s g).mulVec x ∈ W
  have ssup (V W : Submodule k (J → k)) (hv : st V) (hw : st W) : st (V ⊔ W) := by
    intro g x hx
    obtain ⟨u,hu,w,hw',rfl⟩ := Submodule.mem_sup.mp hx
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem_sup (hv g u hu) (hw g w hw')
  intro U hU
  let C := {W : Submodule k (J → k) | st W ∧ Disjoint U W}
  have ne : C.Nonempty := by
    refine ⟨⊥,?_,disjoint_bot_right⟩
    intro g x hx
    rw [(Submodule.mem_bot k).mp hx,Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  obtain ⟨W,⟨hw,hd⟩,hm⟩ := wellFounded_gt.has_min C ne
  refine ⟨W,hw,hd,codisjoint_iff.mpr (gen _ ?_)⟩
  intro A _ r hr e he x
  have h : ∀ g, ∀ z ∈ (U ⊔ W).comap e, (r g).mulVec z ∈ (U ⊔ W).comap e := by
    intro g z hz
    rw [Submodule.mem_comap,← he]
    exact ssup U W hU hw g _ hz
  obtain ⟨D,hD,hc⟩ := hr _ h
  have dd : Disjoint (U ⊔ W) (D.map e) := by
    apply Submodule.disjoint_def.mpr
    rintro _ hz ⟨z,hz',rfl⟩
    rw [Submodule.disjoint_def.mp hc.disjoint z hz hz',map_zero]
  have sd : st (D.map e) := by
    rintro g _ ⟨z,hz,rfl⟩
    rw [he]
    exact Submodule.mem_map_of_mem (hD g z hz)
  have eq : W = W ⊔ D.map e := by
    by_contra hh
    exact hm _ ⟨ssup _ _ hw sd,hd.disjoint_sup_right_of_disjoint_sup_left dd⟩
      (lt_of_le_of_ne le_sup_left hh)
  have hx : x ∈ (U ⊔ W).comap e ⊔ D := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _ hu ((show D.map e ≤ U ⊔ W from
    (sup_eq_left.mp eq.symm).trans le_sup_right) (Submodule.mem_map_of_mem hv))

theorem ssSum (r : H → Matrix L L k) (s : H → Matrix J J k) (hr : SS r) (hs : SS s) :
    SS (fun g => Matrix.fromBlocks (r g) 0 0 (s g)) := by
  let e : (L → k) →ₗ[k] (L ⊕ J → k) :=
    { toFun := fun x => Sum.elim x 0
      map_add' := by intro x y; funext i; cases i <;> simp
      map_smul' := by intro c x; funext i; cases i <;> simp }
  let d : (J → k) →ₗ[k] (L ⊕ J → k) :=
    { toFun := fun x => Sum.elim 0 x
      map_add' := by intro x y; funext i; cases i <;> simp
      map_smul' := by intro c x; funext i; cases i <;> simp }
  apply ssGen
  intro W h
  have he := h L r hr e (by
    intro g x
    change (Matrix.fromBlocks (r g) 0 0 (s g)).mulVec (Sum.elim x 0) = Sum.elim ((r g).mulVec x) (0 : J → k)
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim ((r g).mulVec x + (0 : Matrix L J k).mulVec 0)
      ((0 : Matrix J L k).mulVec x + (s g).mulVec 0) = _
    simp)
  have hd := h J s hs d (by
    intro g x
    change (Matrix.fromBlocks (r g) 0 0 (s g)).mulVec (Sum.elim 0 x) = Sum.elim (0 : L → k) ((s g).mulVec x)
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim ((r g).mulVec 0 + (0 : Matrix L J k).mulVec x)
      ((0 : Matrix J L k).mulVec 0 + (s g).mulVec x) = _
    simp)
  apply top_unique
  intro x _
  have hh : e (x ∘ Sum.inl) + d (x ∘ Sum.inr) = x := by
    funext i
    cases i <;> simp [e,d]
  rw [← hh]
  exact W.add_mem (he _) (hd _)

theorem ssMany {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
    (r : ∀ i, H → Matrix (A i) (A i) k) (hr : ∀ i, SS (r i)) :
    SS (fun g => Matrix.blockDiagonal' fun i => r i g) := by
  let e (i : ι) : (A i → k) →ₗ[k] ((Σ j,A j) → k) :=
    { toFun := fun x z => if h : z.1 = i then x (cast (congrArg A h) z.2) else 0
      map_add' := by intro x y; funext z; simp; split_ifs <;> simp
      map_smul' := by intro c x; funext z; simp }
  apply ssGen
  intro W h
  have he (i : ι) := h (A i) (r i) (hr i) (e i) (by
    intro g x
    funext z
    obtain ⟨j,a⟩ := z
    simp only [Matrix.mulVec,dotProduct,← Finset.univ_sigma_univ,Finset.sum_sigma]
    rw [Fintype.sum_eq_single j]
    · by_cases hji : j = i
      · subst j; simp [e,Matrix.mulVec,dotProduct]
      · simp [e,hji]
    · intro j' hj
      apply Finset.sum_eq_zero
      intro l _
      rw [Matrix.blockDiagonal'_apply',dite_eq_right hj.symm,zero_mul])
  apply top_unique
  intro x _
  have hh : ∑ i, e i (fun a => x ⟨i,a⟩) = x := by
    funext z
    obtain ⟨j,a⟩ := z
    rw [Finset.sum_apply,Fintype.sum_eq_single j]
    · simp [e]
    · intro i hi
      simp [e,hi.symm]
  rw [← hh]
  exact W.sum_mem fun i _ => he i _

end MF

namespace MF

private theorem trSum {k L J : Type} [Field k] [Fintype L] [Fintype J]
    (A : Matrix L L k) (B : Matrix J J k) :
    (Matrix.fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

set_option maxHeartbeats 400000 in
theorem blocks {k H : Type} [Field k] [CharZero k] [Group H]
    (n : ℕ) (δ : H →* Matrix (Fin (2*n+1)) (Fin (2*n+1)) k)
    (l n₀ : ℕ) (d : Fin l → ℕ) (σ : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) k)
    (σ₀ : H →* Matrix (Fin (2*n₀+1)) (Fin (2*n₀+1)) k)
    (hsδ : SS δ) (hs : ∀ i, SS (σ i)) (hs₀ : SS σ₀)
    (ht : ∀ g, (δ g).trace + 2 = (σ₀ g).trace + ∑ i, ((σ i g).trace + (σ i g⁻¹).trace)) :
    let I := Fin (2*n+1)
    let J := (Σ i : Fin l, Fin (d i) ⊕ Fin (d i)) ⊕ Fin (2*n₀+1)
    let plus := fun g => Matrix.fromBlocks (δ g) 0 0 (1 : Matrix (Fin 2) (Fin 2) k)
    let levi := fun g : H => Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i : Fin l => Matrix.fromBlocks (σ i g) 0 0 (σ i g⁻¹).transpose))
      0 0 (σ₀ g)
    ∃ (D : Matrix J (I ⊕ Fin 2) k) (E : Matrix (I ⊕ Fin 2) J k),
      D * E = 1 ∧ E * D = 1 ∧ ∀ g, levi g * D = D * plus g := by
  intro I J plus levi
  let r : H →* Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) k :=
    { toFun := plus
      map_one' := by simp [plus,Matrix.fromBlocks_one]
      map_mul' := by intro x y; simp [plus,Matrix.fromBlocks_multiply] }
  let s : H →* Matrix J J k :=
    { toFun := levi
      map_one' := by
        simp only [levi,inv_one,map_one,Matrix.transpose_one,Matrix.fromBlocks_one]
        rw [show Matrix.blockDiagonal' (fun i : Fin l =>
          (1 : Matrix (Fin (d i) ⊕ Fin (d i)) (Fin (d i) ⊕ Fin (d i)) k)) = 1 from
          Matrix.blockDiagonal'_one,Matrix.fromBlocks_one]
      map_mul' := by
        intro x y
        dsimp [levi, J]
        rw [Matrix.fromBlocks_multiply]
        simp only [map_mul,mul_inv_rev,Matrix.transpose_mul,Matrix.fromBlocks_multiply,
          Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,← Matrix.blockDiagonal'_mul] }
  apply equivMat r s
  · have hone : SS (fun _ : H => (1 : Matrix (Fin 2) (Fin 2) k)) := by
      intro W _
      obtain ⟨W',hw⟩ := exists_isCompl W
      exact ⟨W',fun _ _ hx => by rwa [Matrix.one_mulVec],hw⟩
    exact ssSum δ _ hsδ hone
  · exact ssSum _ σ₀ (ssMany (fun i g => Matrix.fromBlocks (σ i g) 0 0 (σ i g⁻¹).transpose)
      (fun i => ssSum _ _ (hs i) (ssDual (σ i) (hs i)))) hs₀
  · intro g
    change (plus g).trace = (levi g).trace
    simp only [plus,levi,trSum,Matrix.trace_blockDiagonal',Matrix.trace_transpose]
    rw [add_comm _ (σ₀ g).trace]
    simpa using ht g
end MF
