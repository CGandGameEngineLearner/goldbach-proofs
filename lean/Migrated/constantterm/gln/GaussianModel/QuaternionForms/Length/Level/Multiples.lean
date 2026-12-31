-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Length.Level.IdealProduct
import GaussianModel.QuaternionForms.ValuedFieldLimits.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Filter Topology Submodule Levels
open scoped ENNReal Pointwise

variable {E M N ι : Type} [VField E] [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]
  {X X' Y Y' Z : Submodule (𝒪 E)ᵐᵒᵖ M} {x : M} {a b c e : 𝒪 E} {s t : ℝ} {α : Type*} (f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N)

namespace Levels

variable (E) in
def atLeast (s : ℝ) : Ideal (𝒪 E) := ⟨⟨⟨{c | s ≤ v (c : E)}, le_v_add⟩, by simp⟩, fun c a h => le_trans h (v_le_mul_left c.2 a)⟩

instance : (atLeast E s).IsTwoSided := ⟨fun {a} c h => le_trans h (v_le_mul_right c.2 a)⟩

theorem le_v_int (h : s ≤ 0) (c : 𝒪 E) : s ≤ v (c : E) := le_trans (mod_cast h) c.v_nonneg

variable (E) in
theorem exists_near (p : 0 ≤ s) (l : s < t) : ∃ c : 𝒪 E, Within s t (c : E) :=
  let ⟨c, w⟩ := exists_within E l; ⟨.mk c (le_v_of_le w.le p), w⟩

variable (E) in
theorem exists_pure [HasPure E] (p : 0 ≤ s) : ∃ c : 𝒪 E, Within s s (c : E) :=
  let ⟨c, w⟩ := HasPure.out (F := E) s; ⟨.mk c (le_v_of_le w.le p), w⟩

theorem exists_quotient {r} (w : Within r s (c : E)) (h : t ≤ v (a : E)) (l : s ≤ t) : ∃ b : 𝒪 E, (t - s : ℝ) ≤ v (b : E) ∧ b * c = a :=
  ⟨.mk _ (le_v_mul_of_le (r := 0) h w.inv (by linarith)), le_v_mul h w.inv, 𝒪.ext (Ring.inverse_mul_cancel_right _ _ w.unit)⟩

theorem mem_of_smul (h : Saturated Y) (u : IsUnit (c : E)) (m : op c • x ∈ Y) : x ∈ Y := h.mem_of_smul_mem (a := c) (isUnit_iff_rank.1 u) m

end Levels

theorem smul_mem_mulϖ (h : s ≤ v (c : E)) (m : x ∈ X) : op c • x ∈ mulϖ s X := smul_mem_times (J := atLeast E s) h m

theorem Levels.exists_common (h : s ≤ v (a : E)) (u : IsUnit (a : E)) (m : x ∈ mulϖ s X) :
    ∃ b c : 𝒪 E, a = b * c ∧ s ≤ v (c : E) ∧ IsUnit (c : E) ∧ ∃ y ∈ X, op c • y = x := by
  obtain ⟨c, k, y, my, rfl⟩ := (mem_times (J := atLeast E s)).1 m
  obtain ⟨γ, p, q, hc, ha⟩ := exists_column c a
  rw [ha, 𝒪.coe_mul] at u
  exact ⟨q, _, ha, add_mem k (Ideal.mul_mem_left _ γ h), isUnit_of_mul_isUnit_right u, _, X.smul_mem (op p) my, by rw [smul_smul, ← op_mul, ← hc]⟩

theorem mem_mulϖ : x ∈ mulϖ s X ↔ ∃ c : 𝒪 E, s ≤ v (c : E) ∧ IsUnit (c : E) ∧ ∃ y ∈ X, op c • y = x := by
  refine ⟨fun m => ?_, fun ⟨c, h, _, y, m, e⟩ => e ▸ smul_mem_mulϖ h m⟩
  obtain ⟨a, w⟩ := exists_near E (le_max_right s 0) (lt_add_one _)
  obtain ⟨_, c, -, h⟩ := exists_common (le_v_of_le w.le (le_max_left ..)) w.unit m
  exact ⟨c, h⟩

theorem Within.exists_of_mem_mulϖ {r} (p : Within r s (c : E)) (m : x ∈ mulϖ s X) : ∃ y ∈ X, op c • y = x := by
  obtain ⟨a, h, -, y, k, rfl⟩ := mem_mulϖ.1 m
  obtain ⟨b, -, rfl⟩ := exists_quotient p h le_rfl
  exact ⟨_, X.smul_mem (op b) k, smul_smul ..⟩

theorem Within.mem_mulϖ (p : Within s s (c : E)) : x ∈ mulϖ s X ↔ ∃ y ∈ X, op c • y = x :=
  ⟨p.exists_of_mem_mulϖ, fun ⟨_, m, e⟩ => e ▸ smul_mem_mulϖ p.le m⟩

theorem mulϖ_le_iff : mulϖ s X ≤ Y ↔ X ≤ divϖ s Y := times_le_iff (J := atLeast E s)
theorem mem_divϖ : x ∈ divϖ s Y ↔ ∀ c : 𝒪 E, s ≤ v (c : E) → op c • x ∈ Y := .rfl

theorem Levels.mem_divϖ_of_within {r} (p : Within r s (c : E)) (m : op c • x ∈ Y) : x ∈ divϖ s Y := fun a h => by
  obtain ⟨b, rfl⟩ := 𝒪.coe_divides.1 (p.divides h)
  simpa [mul_smul] using Y.smul_mem (op b) m

theorem Within.mem_divϖ (p : Within s s (c : E)) : x ∈ divϖ s Y ↔ op c • x ∈ Y := ⟨(· c p.le), mem_divϖ_of_within p⟩
theorem mulϖ_le (s : ℝ) (X : Submodule (𝒪 E)ᵐᵒᵖ M) : mulϖ s X ≤ X := times_le (J := atLeast E s)
theorem mulϖ_of_nonpos (h : s ≤ 0) : mulϖ s X = X := (mulϖ_le ..).antisymm fun x m => by simpa using smul_mem_mulϖ (le_v_int h 1) m
@[simp] theorem mulϖ_zero : mulϖ 0 X = X := mulϖ_of_nonpos le_rfl
theorem Levels.mulϖ_max : mulϖ (max s 0) X = mulϖ s X := by obtain h | h := le_total s 0 <;> simp [h, mulϖ_of_nonpos]

@[gcongr] theorem mulϖ_mono (l : t ≤ s) (h : X ≤ Y) : mulϖ s X ≤ mulϖ t Y :=
  times_mono (J := atLeast E s) (J' := atLeast E t) (fun _ k => le_v_of_le k l) h

@[gcongr] theorem divϖ_mono (l : s ≤ t) (h : X ≤ Y) : divϖ s X ≤ divϖ t Y := fun _ m c k => h (m c (le_v_of_le k l))
@[simp] theorem mulϖ_bot : mulϖ s (⊥ : Submodule (𝒪 E)ᵐᵒᵖ M) = ⊥ := bot_unique (mulϖ_le ..)
theorem mulϖ_sup : mulϖ s (X ⊔ Y) = mulϖ s X ⊔ mulϖ s Y := times_sup (J := atLeast E s)
theorem mulϖ_iSup {α : Sort*} (X : α → Submodule (𝒪 E)ᵐᵒᵖ M) : mulϖ s (⨆ i, X i) = ⨆ i, mulϖ s (X i) := times_iSup (J := atLeast E s) X
theorem map_mulϖ : (mulϖ s X).map f = mulϖ s (X.map f) := map_times (J := atLeast E s) f
theorem mulϖ_mulϖ_le : mulϖ s (mulϖ t X) ≤ mulϖ (s + t) X := mulϖ_le_iff.2 <| mulϖ_le_iff.2 fun x m a h b k => by
  rw [smul_smul, ← op_mul]; exact smul_mem_mulϖ (le_v_mul_of_le h k (add_comm ..).le) m

theorem Levels.le_mulϖ_of_within {r u} (w : Within s u (c : E)) (q : 0 ≤ t) (l : u + t ≤ r) : mulϖ r X ≤ mulϖ s (mulϖ t X) :=
  mulϖ_le_iff.2 fun x m a h => by
    obtain ⟨b, k, rfl⟩ := exists_quotient w h (by linarith)
    rw [op_mul, mul_smul]; exact smul_mem_mulϖ w.le (smul_mem_mulϖ (le_v_of_le k (by linarith)) m)

theorem le_mulϖ_mulϖ (p : 0 ≤ s) (q : 0 ≤ t) {r} (l : s + t < r) : mulϖ r X ≤ mulϖ s (mulϖ t X) :=
  let ⟨_, w⟩ := exists_near E p (lt_sub_iff_add_lt.2 l); le_mulϖ_of_within w q (by simp)

theorem Levels.exists_fg_between (w : Within s t (c : E)) (g : X.FG) : ∃ Z, Z.FG ∧ mulϖ t X ≤ Z ∧ Z ≤ mulϖ s X := by
  induction X, g using fg_induction with
  | singleton x =>
    refine ⟨_, fg_span_singleton (op c • x), mulϖ_le_iff.2 ?_, ?_⟩ <;> rw [span_singleton_le_iff_mem]
    exacts [mem_divϖ_of_within w (mem_span_singleton_self _), smul_mem_mulϖ w.le (mem_span_singleton_self _)]
  | sup _ _ _ _ a b =>
    obtain ⟨⟨_, g, h, k⟩, _, g', h', k'⟩ := And.intro a b
    simp only [mulϖ_sup]; exact ⟨_, g.sup g', sup_le_sup h h', sup_le_sup k k'⟩

theorem Levels.exists_fg_le_mulϖ (g : Z.FG) (l : Z ≤ mulϖ s X) : ∃ Y ≤ X, Y.FG ∧ Z ≤ mulϖ s Y := by
  induction Z, g using fg_induction with
  | singleton x =>
    obtain ⟨c, h, -, y, m, rfl⟩ := mem_mulϖ.1 (l (mem_span_singleton_self x))
    exact ⟨_, by simpa, fg_span_singleton y, by simpa using smul_mem_mulϖ h (mem_span_singleton_self y)⟩
  | sup _ _ _ _ a b =>
    obtain ⟨⟨_, h, g, k⟩, _, h', g', k'⟩ := (sup_le_iff.1 l).imp a b
    exact ⟨_, sup_le h h', g.sup g', (sup_le_sup k k').trans mulϖ_sup.ge⟩

@[simp] theorem mem_mulϖ_top : a ∈ mulϖ s (⊤ : RIdeal (𝒪 E)) ↔ s ≤ v (a : E) := mem_times_top (J := atLeast E s)

@[simp] theorem mem_mulϖ_top_pi [Finite ι] {x : ι → 𝒪 E} : x ∈ mulϖ s (⊤ : Submodule (𝒪 E)ᵐᵒᵖ _) ↔ ∀ i, s ≤ v (x i : E) :=
  mem_times_pi (J := atLeast E s)

theorem Levels.mem_pi_of_within {x : ι → 𝒪 E} (w : Within s t (c : E)) (h : ∀ i, t ≤ v (x i : E)) : x ∈ mulϖ s (⊤ : Submodule (𝒪 E)ᵐᵒᵖ _) := by
  choose y _ e using fun i => exists_quotient w (h i) le_rfl
  exact mem_mulϖ.2 ⟨c, w.le, w.unit, y, trivial, funext e⟩

theorem mem_mulϖ_top_pi_of_lt {x : ι → 𝒪 E} (h : ∀ i, t ≤ v (x i : E)) (l : s < t) : x ∈ mulϖ s (⊤ : Submodule (𝒪 E)ᵐᵒᵖ _) := by
  obtain p | p := le_total s 0
  · simp [mulϖ_of_nonpos p]
  · exact mem_pi_of_within (exists_near E p l).choose_spec h

theorem Saturated.divϖ_eq (h : Saturated Y) : divϖ s Y = Y := by
  obtain ⟨a, w⟩ := exists_near E (le_max_right s 0) (lt_add_one _)
  exact le_antisymm (fun x m => mem_of_smul h w.unit (m a (le_v_of_le w.le (le_max_left ..)))) (mulϖ_le_iff.1 (mulϖ_le ..))

end QuaternionForms
