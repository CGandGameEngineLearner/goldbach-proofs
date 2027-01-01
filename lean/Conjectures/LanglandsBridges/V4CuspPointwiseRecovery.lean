import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Patch
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Support
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Pair
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Quot
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Norm
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Vanish
import Conjectures.LanglandsBridges.V4CuspPointwiseRecovery.Recover
open HFD.Cyclic CPR
set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.V4CuspPointwiseRecovery : (by
  classical
  exact
    ∀ (A I B Ω Y : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Countable Ω] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (rat good : A → Prop) (rad : B → A → Prop)
      (D Δ : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (R : I → Finset A) (C : Subring ℂ) (c : I → C)
      (reps : ℕ → A → Finset A) (S : B → Finset A → Finset A)
      (shell : ℕ → Finset A) (χ : Δ →* Cˣ) (ν : A →* ℂˣ)
      (p : A → Y) (act : A → Y → Y) (μ : MeasureTheory.Measure Y)
      [MeasureTheory.IsFiniteMeasureOnCompacts μ] [MeasureTheory.Measure.IsOpenPosMeasure μ],
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let avg := fun (f : Ω → ℂ) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    IsOpen (D : Set A) → (∀ a, good a → a∈D) →
    (∀ x y, lab x = lab y ↔ x⁻¹*y∈D) →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (∀ a, rat a → ∃ δ : Δ, δ.val = a ∧ χ δ = 1) →
    Topology.IsQuotientMap p →
    (∀ x y, p x = p y ↔ x*y⁻¹∈Δ) →
    (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) →
    (∀ a x, act a (p x) = p (x*a)) →
    Continuous ν → (∀ δ : Δ, ‖((χ δ).val : ℂ)‖ = ‖(ν δ.val : ℂ)‖) →
    (∀ t x, (∃ δ : Δ, ∃ y∈shell t, ∃ j∈J t, x = δ.val*y*j) ∨
      ∃ b : B, ∀ u, rad b u → ∃ δ : Δ, χ δ = 1 ∧ ∃ j∈J t, u*x = δ.val*x*j) →
    (∀ b W, (S b W).Nonempty ∧ ∀ a∈S b W, rad b a) →
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I) (P : Finset B) (E : Finset Δ),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ δ∈E, ∀ x∈L, f (lab (δ.val*x)) = σ (χ δ).val * f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        ∀ b∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad b y →
          (∑ a∈S b W, f (lab (a*y*x))) = 0) →
    ∃ (x₁ : A) (f : Ω → ℂ) (S' : B → Finset A → Finset A)
      (m : ℕ → ℕ) (b : ∀ t, Fin (m t) → A) (z : ∀ t, Ω → Fin (m t) → ℂ),
      let h := fun x => f (lab x)
      let Z := span h
      f (lab x₁) = 1 ∧
      (∀ a, rat a → ∀ x, f (lab (a*x)) = f (lab x)) ∧
      (∀ a, good a → tr a h = h) ∧
      (∀ i x, (∑ a∈R i, f (lab (x*a))) = (c i : ℂ) * f (lab x)) ∧
      (∀ s W, (S' s W).Nonempty ∧ (∀ a∈S' s W, rad s a) ∧
        ∀ x∈W, ∀ y, rad s y → (∑ a∈S' s W, f (lab (a*y*x))) = 0) ∧
      (∀ g∈Z, (∀ δ : Δ, ∀ x, g (δ.val*x) = ((χ δ).val : ℂ) * g x) ∧
        IsLocallyConstant (fun a => tr a g) ∧ (g ≠ 0 → span g = Z)) ∧
      (∀ t, ∃ V : Submodule ℂ (A → ℂ), FiniteDimensional ℂ V ∧
        Module.finrank ℂ V ≤ (shell t).card ∧
        ∀ g, g∈V ↔ g∈Z ∧ ∀ j∈J t, tr j g = g) ∧
      (∀ t, ∀ x g : Fin ((shell t).card + 1) → A,
        (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
      ∀ t i x g, (∑ j, z t i j * avg f t (x*b t j) g) =
        avg f t (pt t i) g * f (lab x)) := by
  classical
  intro A I B Ω Y _ _ _ _ _ _ _ _ rat good rad D Δ J lab x₀ pt R C c reps S shell χ ν
    p act μ _ _ tr span avg ho hg hl hJ hbase hpt hr hrat hp hpΔ ha hap hν hχ red hs hyp
  obtain ⟨f,hx,hc,he,hv⟩ := CPR.patch A I B Ω rad Δ lab x₀ R C c S χ hyp
  let F : A → ℂ := fun x => f (lab x)
  have hn : F ≠ 0 := fun e => one_ne_zero (hx.symm.trans (congrFun e x₀))
  have hD : ∀ a∈D, T a F = F := by
    intro a h
    funext x
    exact congrArg f ((hl x (x*a)).mpr (by rwa [inv_mul_cancel_left])).symm
  let χ₀ := fun δ : Δ => ((χ δ).val : ℂ)
  let c₀ := fun i => (c i : ℂ)
  have cv := charProp Δ χ₀ F hc
  have sm := smooth D ho F hD
  have sup (t : ℕ) := CPR.support Δ (J t) (shell t) C χ rad S F hc hs hv (red t)
  have fd (t : ℕ) := CPR.bound (Z F) (J t) Δ χ₀ (shell t) cv (sup t)
  obtain ⟨P,a,hP,hsym,ha0,htr⟩ :=
    CPR.pairing A Y Δ J shell C χ ν p act μ hp hpΔ ha hap hν hχ (Z F) cv sm hJ hbase sup
  have eigen (i) : ∑ g∈R i, T g F = c₀ i • F := by
    funext x
    rw [Finset.sum_apply]
    exact he i x
  obtain ⟨h,hmem,hnz,hd,hei,hir⟩ :=
    CPR.quot A I F D R c₀ P a hn hD eigen (by
      intro g gm
      obtain ⟨t,ht⟩ := level g (sm g gm) J hbase
      exact ⟨J t,(hJ t).1,(hJ t).2,ht⟩) (by
      intro L hL _
      obtain ⟨t,ht⟩ := hbase L hL
      exact CPR.admiss (Z F) L J t ht (fd t).1) hP hsym ha0 htr
  obtain ⟨x₁,u,hx₁,hm,hfix,hev,hi⟩ := CPR.normed A I Ω F h D R c₀ lab hl hmem hnz hd hei hir
  let H := fun x => u (lab x)
  have hne : H ≠ 0 := fun e => one_ne_zero (hx₁.symm.trans (congrFun e x₁))
  have le : Z H ≤ Z F := Zle hm
  have fb (t : ℕ) := CPR.bound (Z H) (J t) Δ χ₀ (shell t)
    (fun g hgm => cv g (le hgm)) (fun g hgm => sup t g (le hgm))
  obtain ⟨hdets,m,b,z,hz⟩ := CPR.recover A Ω D J pt reps shell hr H hne hfix hi fb (hbase D ho)
  choose S' hS' using fun s W => CPR.vanish F (rad s) (S s) (hs s) (hv s) H hm W
  refine ⟨x₁,u,S',m,b,z,hx₁,?_,fun a hga => hfix a (hg a hga),hev,hS',?_,?_,hdets,hz⟩
  · intro a hra x
    obtain ⟨δ,rfl,hδ⟩ := hrat a hra
    change H (δ.val*x) = H x
    rw [cv H hm]
    simp [χ₀,hδ]
  · intro g hgm
    exact ⟨cv g (le hgm),sm g (le hgm),hi g hgm⟩
  · intro t
    exact ⟨fixed (Z H) (J t),(fb t).1,(fb t).2,fun _ => Iff.rfl⟩