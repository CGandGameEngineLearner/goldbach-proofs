import Mathlib
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Linear

namespace AL

private theorem sameEntries {k : Type} [Field k] {n : ℕ}
    (A B : (PL.PCMat k n)ˣ) (h : PL.pcSame A.val B.val) (i j u v : Fin n) :
    A.val i u * (A⁻¹).val v j = B.val i u * (B⁻¹).val v j := by
  obtain ⟨z,hz⟩ := h
  have hi : (A⁻¹).val = ((z⁻¹ : kˣ) : k) • (B⁻¹).val := by
    calc
      _ = (A⁻¹).val * (A.val * (((z⁻¹ : kˣ) : k) • (B⁻¹).val)) := by
        have he : A.val * (((z⁻¹ : kˣ) : k) • (B⁻¹).val) = 1 := by
          rw [hz,smul_mul_assoc,mul_smul_comm,smul_smul,Units.mul_inv,one_smul,Units.mul_inv]
        rw [he,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  rw [hz,hi,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_mul_mul_comm,Units.mul_inv,one_mul]

private theorem adjust {l n : ℕ} [Fact l.Prime] {k Γ : Type} [NormedField k]
    [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    (a : Γ → (PL.PCMat k n)ˣ)
    (hmul : ∀ g h, PL.pcSame (a (g*h)).val ((a g).val * (a h).val))
    (b : Γ → PL.PCMat k n) (hb : PL.pcCoeff l b)
    (hs : ∀ g, PL.pcSame (b g) (a g).val) (hd : ∀ g, (b g).det = 1)
    (he : ∀ g h, PL.pcSame (a g).val (a h).val → b g = b h) :
    ∃ c : Γ → PL.PCMat k n, PL.pcCoeff l c ∧ c 1 = 1 ∧
      (∀ g, (c g).det = 1 ∧ PL.pcSame (c g) (a g).val) ∧
      (∀ g h, PL.pcSame (a g).val (a h).val → c g = c h) := by
  have h1 : PL.pcSame (a 1).val 1 := by
    have hh := hmul 1 1
    rw [one_mul] at hh
    obtain ⟨z,hz⟩ := hh.symm
    refine ⟨z,?_⟩
    have hz' := congrArg (fun X => X * ((a 1)⁻¹).val) hz
    simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,smul_mul_assoc] using hz'
  obtain ⟨w,hw⟩ := ((hs 1).trans h1).symm
  have hw' : (w : k)^n = 1 := by
    have h := congrArg Matrix.det hw
    rw [Matrix.det_smul,hd,Matrix.det_one,mul_one,Fintype.card_fin] at h
    exact h.symm
  refine ⟨_,hb.lc_smul (fun _ => w) (IsLocallyConstant.const w),hw.symm,fun g => ⟨?_,?_⟩,?_⟩
  · rw [Matrix.det_smul,Fintype.card_fin,hw',hd,one_mul]
  · exact PL.pcSame.trans ⟨w,rfl⟩ (hs g)
  · intro g h hgh
    rw [he g h hgh]

set_option maxHeartbeats 400000 in
theorem sectionRep : (by
  classical
  exact
    ∀ (l n : ℕ) [Fact l.Prime] (k Γ : Type) [NormedField k]
      [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ],
    let I := Fin n
    let M := Matrix I I k
    let same := fun A B : M => ∃ z : kˣ, A = (z : k) • B
    let coeff := fun b : Γ → M => (∀ i j, Continuous (fun g => b g i j)) ∧
      ∃ L : Subalgebra (Padic l) k, FiniteDimensional (Padic l) L ∧ ∀ g i j, b g i j ∈ L
    ∀ (a : Γ → Mˣ) (L : Subalgebra (Padic l) k),
    let entry := fun (g : Γ) (i j u v : I) => (a g).val i u * ((a g)⁻¹).val v j
    2 ≤ n → FiniteDimensional (Padic l) L →
    (∀ g h, same (a (g*h)).val ((a g).val * (a h).val)) →
    (∀ i j u v, Continuous (fun g => entry g i j u v)) →
    (∀ g i j u v, entry g i j u v ∈ L) →
    ∃ b : Γ → M, coeff b ∧ b 1 = 1 ∧ (∀ g, (b g).det = 1 ∧ same (b g) (a g).val) ∧
      (∀ g h, same (a g).val (a h).val → b g = b h)) := by
  classical
  intro l n _ k Γ _ _ _ _ _ _ _ _ _ _ I M same coeff a L entry hn hL hmul hcont hmem
  have : IsUltrametricDist k := IsUltrametricDist.of_normedAlgebra (Padic l)
  have hc : Continuous entry := continuous_pi fun i => continuous_pi fun j =>
    continuous_pi fun u => continuous_pi fun v => hcont i j u v
  let X := Set.range entry
  let p : Γ → X := fun g => ⟨entry g,g,rfl⟩
  have hp : Continuous p := hc.subtype_mk _
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_range hc)
  let i₀ : I := ⟨0,by omega⟩
  have hpoint : ∀ x : X, ∃ w, x.val i₀ i₀ w w ≠ 0 := by
    rintro ⟨_,g,rfl⟩
    have h : ∑ w, entry g i₀ i₀ w w = 1 := by
      change ((a g).val * ((a g)⁻¹).val) i₀ i₀ = 1
      rw [Units.mul_inv,Matrix.one_apply_eq]
    by_contra! he
    have hz : ∑ w, entry g i₀ i₀ w w = 0 := Finset.sum_eq_zero (fun w _ => he w)
    exact one_ne_zero (h.symm.trans hz)
  choose w hw using hpoint
  have eval (i j u v : I) : Continuous (fun x : X => x.val i j u v) :=
    (continuous_apply v).comp ((continuous_apply u).comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))
  obtain ⟨m,c,q,hq,hpiv⟩ := PL.finite_center_choice
    (fun x : X => {y : X | y.val i₀ i₀ (w x) (w x) ≠ 0})
    (fun x => isOpen_ne_fun (eval _ _ _ _) continuous_const) hw
  let F (t : Fin m) (x : X) : M := Matrix.of fun i j => x.val i i₀ j (w (c t))
  let B (x : X) := F (q x) x
  have hB : PL.pcCoeff l B := by
    refine ⟨fun i j => ?_,L,hL,?_⟩
    · apply continuous_iff_continuousAt.mpr
      intro x
      apply (eval i i₀ j (w (c (q x)))).continuousAt.congr_of_eventuallyEq
      filter_upwards [hq.continuousAt.eventually (isOpen_discrete ({q x} : Set (Fin m)) |>.mem_nhds
        (Set.mem_singleton (q x)))] with y hy
      change q y = q x at hy
      change F (q y) y i j = _
      rw [hy]
      rfl
    · rintro ⟨_,g,rfl⟩ i j
      exact hmem g i i₀ j _
  have hsame (g) : PL.pcSame (B (p g)) (a g).val := by
    let v := w (c (q (p g)))
    have h : (a g).val i₀ v * ((a g)⁻¹).val v i₀ ≠ 0 := hpiv (p g)
    refine ⟨Units.mk0 _ (right_ne_zero_of_mul h),?_⟩
    ext i j
    exact mul_comm _ _
  have hBu (x : X) : IsUnit (B x) := by
    obtain ⟨_,g,rfl⟩ := x
    obtain ⟨z,hz⟩ := hsame g
    change IsUnit (B (p g))
    rw [hz]
    exact IsUnit.smul z (a g).isUnit
  obtain ⟨D,hD,hd,hdet⟩ := PL.pcNormalize (by omega : 0 < n) B hB hBu
  refine adjust (l := l) a hmul (D ∘ p) ?_ (fun g => (hd _).trans (hsame g)) (fun g => hdet _) ?_
  · obtain ⟨L',hL',hm'⟩ := hD.2
    exact ⟨fun i j => (hD.1 i j).comp hp,L',hL',fun g => hm' (p g)⟩
  · intro g h hgh
    apply congrArg D
    apply Subtype.ext
    funext i j u v
    exact sameEntries (a g) (a h) hgh i j u v
end AL
