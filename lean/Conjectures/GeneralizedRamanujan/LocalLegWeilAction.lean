import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD

theorem Single1020 (W : Type) [Group W] [TopologicalSpace W]
    (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (G : Type) [Group G]
    (u : D.degree.ker →* G) (R : G)
    (h : ∀ a b : D.degree.ker, D.frob * a.val = b.val * D.frob → R * u a = u b * R) :
    ∃! f : W →* G, f D.frob = R ∧ ∀ a : D.degree.ker, f a.val = u a := by
  let d := fun x => (D.degree x).toAdd
  have hmul (x y : W) : d (x * y) = d x + d y := by simp [d]
  have hd : d D.frob = 1 := D.degree_frob
  let part : W → D.degree.ker := fun x =>
    ⟨x * (D.frob ^ d x)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
      apply Multiplicative.toAdd.injective
      simp [D.degree_frob,d]⟩
  have dec (x : W) : (part x).val * D.frob ^ d x = x := by simp [part]
  let f := fun x => u (part x) * R ^ d x
  have ha (a : D.degree.ker) : d a.val = 0 := by
    simp [d, (show D.degree a.val = 1 from a.property)]
  have fa (a : D.degree.ker) : f a.val = u a := by
    have pa : part a.val = a := Subtype.ext (by simp [part,ha])
    simp [f,pa,ha]
  have fone : f 1 = 1 := by
    exact (fa 1).trans (map_one u)
  have ffr : f D.frob = R := by
    have pp : part D.frob = 1 := Subtype.ext (by simp [part,hd])
    simp [f,pp,hd]
  let S : Subgroup W :=
    { carrier := {x | ∀ y, f (x * y) = f x * f y}
      one_mem' := fun y => by simp [fone]
      mul_mem' := by
        intro x z hx hz y
        change ∀ t, f (x*t) = f x * f t at hx
        change ∀ t, f (z*t) = f z * f t at hz
        rw [mul_assoc,hx,hz,hx,mul_assoc (f x) (f z) (f y)]
      inv_mem' := by
        intro x hx y
        change ∀ t, f (x*t) = f x * f t at hx
        apply mul_left_cancel (a := f x)
        rw [← mul_assoc (f x) (f x⁻¹) (f y), ← hx (x⁻¹*y), ← hx x⁻¹, mul_inv_cancel, fone, one_mul, mul_inv_cancel_left] }
  have sa (a : D.degree.ker) : a.val ∈ S := by
    intro y
    have pe : part (a.val * y) = a * part y := Subtype.ext (by simp [part,hmul,ha,mul_assoc])
    rw [fa]
    simp [f,hmul,ha,pe,mul_assoc]
  have sf : D.frob ∈ S := by
    intro y
    have pe : D.frob * (part y).val = (part (D.frob*y)).val * D.frob := by
      apply mul_right_cancel (b := D.frob ^ d y)
      rw [mul_assoc,dec,mul_assoc,show D.frob * D.frob ^ d y = D.frob ^ (1+d y) by rw [zpow_add,zpow_one]]
      simpa [hmul,hd] using (dec (D.frob * y)).symm
    rw [ffr]
    change u (part (D.frob*y)) * R ^ d (D.frob*y) = R * (u (part y) * R ^ d y)
    rw [hmul,hd,zpow_add,zpow_one,← mul_assoc,← mul_assoc,h _ _ pe]
  have sm (x : W) : x ∈ S := by
    simpa only [dec] using S.mul_mem (sa (part x)) (S.zpow_mem sf (d x))
  let F : W →* G := { toFun := f, map_one' := fone, map_mul' := fun x y => sm x y }
  refine ⟨F,⟨ffr,fa⟩,?_⟩
  rintro g ⟨hg,hg'⟩
  ext x
  calc
    g x = g ((part x).val * D.frob ^ d x) := by rw [dec]
    _ = F x := by rw [map_mul,hg',map_zpow,hg]; rfl

theorem Conjectures.GeneralizedRamanujan.LocalLegWeilAction : (by
  classical
  exact ∀ (W : Type) [Group W] [TopologicalSpace W] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W)
    (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (u : Fin n → (D.degree.ker →* (V ≃ₗ[ℂ] V))) (R : Fin n → (V ≃ₗ[ℂ] V)),
    (∀ i (a b : D.degree.ker), D.frob * a.val = b.val * D.frob →
      R i * u i a = u i b * R i) →
    (∀ i j, i ≠ j → Commute (R i) (R j)) →
    (∀ i j, i ≠ j → ∀ a, Commute (R i) (u j a)) →
    (∀ i j, i ≠ j → ∀ a b, Commute (u i a) (u j b)) →
    ∃! ρ : (Fin n → W) →* (V ≃ₗ[ℂ] V),
      (∀ i, ρ (Pi.mulSingle i D.frob) = R i) ∧
      ∀ i (a : D.degree.ker), ρ (Pi.mulSingle i a.val) = u i a) := by
  intro W _ _ D n V _ _ u R hcov hRR hRu huu
  let G := V ≃ₗ[ℂ] V
  have leg (i : Fin n) : ∃! f : W →* G, f D.frob = R i ∧ ∀ a : D.degree.ker, f a.val = u i a :=
    Single1020 W D G (u i) (R i) (hcov i)
  let f : Fin n → W →* G := fun i => (leg i).exists.choose
  have hf (i : Fin n) : f i D.frob = R i ∧ ∀ a : D.degree.ker, f i a.val = u i a :=
    (leg i).exists.choose_spec
  have cent (i : Fin n) (g : G) (hR : Commute g (R i)) (hu : ∀ a, Commute g (u i a))
      (x : W) : Commute g (f i x) := by
    let F := (MulAut.conj g).toMonoidHom.comp (f i)
    have eq : F = f i := by
      refine (leg i).unique ?_ (hf i)
      constructor
      · change g * f i D.frob * g⁻¹ = R i
        rw [(hf i).1,hR.eq,mul_inv_cancel_right]
      · intro a
        change g * f i a.val * g⁻¹ = u i a
        rw [(hf i).2 a,(hu a).eq,mul_inv_cancel_right]
    have hx : g * f i x * g⁻¹ = f i x := DFunLike.congr_fun eq x
    exact mul_inv_eq_iff_eq_mul.mp hx
  have comm : Pairwise fun i j => ∀ x y, Commute (f i x) (f j y) := by
    intro i j hij x y
    exact cent j (f i x) (cent i (R j) (hRR j i hij.symm) (hRu j i hij.symm) x).symm
      (fun a => (cent i (u j a) (hRu i j hij a).symm (huu j i hij.symm a) x).symm) y
  refine ⟨MonoidHom.noncommPiCoprod (N := fun _ => W) f comm, ⟨?_,?_⟩,?_⟩
  · intro i
    rw [MonoidHom.noncommPiCoprod_mulSingle, (hf i).1]
  · intro i a
    rw [MonoidHom.noncommPiCoprod_mulSingle, (hf i).2 a]
  · rintro ρ ⟨hr,hu⟩
    refine MonoidHom.pi_ext fun i x => ?_
    have e : ρ.comp (MonoidHom.mulSingle (fun _ : Fin n => W) i) = f i :=
      (leg i).unique ⟨hr i,hu i⟩ (hf i)
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    exact DFunLike.congr_fun e x
