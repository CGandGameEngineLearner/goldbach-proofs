-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Length.Matrix.Law.Additivity

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}

namespace MatrixLaw
variable {M N : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N] {f : M →ₗ[(𝒪 E)ᵐᵒᵖ] N}

theorem share_map (h : Injective f) (X Y) : share (.map f X) (.map f Y) = share X Y := by
  rw [share_map_left, Submodule.comap_map_eq_of_injective h]

omit [Fintype ι] in
theorem pi_sup (X Y : ι → Submodule (𝒪 E)ᵐᵒᵖ M) : Submodule.pi .univ X ⊔ .pi .univ Y = .pi .univ fun i => X i ⊔ Y i := by
  refine le_antisymm (sup_le (Submodule.pi_mono (by simp)) (Submodule.pi_mono (by simp))) fun x m => ?_
  choose a h b k e using fun i => Submodule.mem_sup.1 (m i trivial)
  exact Submodule.mem_sup.2 ⟨a, fun i _ => h i, b, fun i _ => k i, funext e⟩

theorem mulϖ_pi (s : ℝ) : mulϖ s (⊤ : Submodule (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E)) = .pi .univ fun _ => mulϖ s ⊤ := by ext; simp

theorem exists_lat_scalar [DecidableEq ι] (a : Matrix ι κ E) :
    ∃ (S : Matrix ι ι E) (c : E), Retract S S ∧ Like a c ∧ lat (S * a) = lat (diagonal fun _ => c) := by
  obtain ⟨d, e⟩ := exists_eq_lat (fg_lat a)
  obtain ⟨S, c, r, h⟩ := exists_conj_scalar d
  have : lat (S * a) = lat (diagonal fun _ => c) := by
    rw [lat_mul, e, ← lat_mul, ← h]
    exact le_antisymm (lat_le_lat.2 ⟨S, r.left, by rw [mul_assoc _ S, r.eq, mul_one]⟩) (lat_le_lat.2 ⟨S, r.left, rfl⟩)
  exact ⟨S, c, r, ⟨fun s => by simpa [(within_of_mul_eq_one (s := 0) (s' := 0) r.eq r.left (by simpa using r.left)).rks_mul_left] using rks_eq_of_lat this s⟩, this⟩

theorem exists_img_pi (a : Matrix ι κ (𝒪 E)) : ∃ (u : Module.End (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E)) (c : 𝒪 E), Injective u ∧ Submodule.map u ⊤ = ⊤ ∧
    Like (val a) c ∧ (Mx.img a).map u = .pi .univ fun _ => img c := by
  classical
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, 1, injective_id, Subsingleton.elim .., ⟨by simp [Subsingleton.elim a 0]⟩, Subsingleton.elim ..⟩
  obtain ⟨S, c, ⟨r, p, -⟩, l, e⟩ := exists_lat_scalar (val a)
  obtain ⟨y, q, k⟩ := lat_le_lat.1 e.ge
  lift c to 𝒪 E using le_v_diagonal.1 (k ▸ v_mid p q (v_val a)) i
  lift S to Matrix ι ι (𝒪 E) using p
  have r : S * S = 1 := val_inj.1 (by rwa [val_mul, val_one])
  have i : Involutive (lin S) := fun x => by simp [r]
  refine ⟨lin S, c, i.injective, by simp [LinearMap.range_eq_top, i.surjective], l, ?_⟩
  rw [← img_mul, ← img_diagonal]
  rw [← val_mul, show (diagonal fun _ : ι => (c : E)) = val (diagonal fun _ => c) from (diagonal_map (map_zero (𝒪.incl E))).symm] at e
  exact le_antisymm (lat_val_le.1 e.le) (lat_val_le.1 e.ge)

end MatrixLaw

section
variable (a : Matrix ι κ (𝒪 E))

@[simp] theorem rk_val : rk (val a) = rk a := rk_map (φ := 𝒪.incl E) (fun _ => rfl) a

theorem rk_red : rk (a.map red) = Mx.rks 0 (val a) := by
  obtain ⟨q, h⟩ := exists_splits 0 (val a)
  lift q to Matrix κ ι (𝒪 E) using by simpa using h.inv
  have e : a.map red = (a * q * a).map red := Matrix.ext fun i j => red_eq_red.2 (by simpa [-val_mul, ← val_mul] using rks_eq_zero_iff.1 h.null i j)
  refine le_antisymm (by grw [e, rk_map_le, ← rk_val, val_mul, val_mul, h.rank_first]) ?_
  have := (saturated_push red (saturated_iff_img.2 ⟨a * q, val_inj.1 (by simpa only [val_mul] using h.idem_left), rfl⟩)).2
  simp only [push_img, Rk_img, rk_nonneg, ENNReal.ofReal_eq_ofReal_iff] at this
  grw [← h.rank_left, ← val_mul, rk_val, ← this, hom_mul, rk_mul_le_left]

theorem Len_top_img : Len ⊤ (Mx.img a) = Mx.len (val a) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← Len.map_eq i, t, e, ← Submodule.pi_top .univ, Len.pi]; simp [l.len]

theorem Len_top_mulϖ_sup_img (s : ℝ) : Len ⊤ (mulϖ s ⊤ ⊔ Mx.img a) = .ofReal (Mx.lenTo s (val a)) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← Len.map_eq i, Submodule.map_sup, map_mulϖ, t, e, mulϖ_pi, pi_sup, ← Submodule.pi_top .univ, Len.pi]
  simp [l.lenTo, QuaternionForms.Len_top_mulϖ_sup_img]

theorem Len_img_mulϖ (s : ℝ) : Len (Mx.img a) (mulϖ s ⊤) = Mx.poleAt s (val a) := by
  obtain ⟨u, c, i, t, l, e⟩ := exists_img_pi a
  rw [← Len.map_eq i, map_mulϖ, t, e, mulϖ_pi]; simp [l.poleAt, QuaternionForms.Len_img_mulϖ]

theorem isUnit_iff_within [DecidableEq ι] {a : Matrix ι ι (𝒪 E)} : IsUnit a ↔ Mx.Within 0 0 (val a) := by
  refine ⟨fun ⟨u, e⟩ => within_of_mul_eq_one (a' := val u.inv) (by rw [← val_mul]; simp [← e]) (v_val a) (by simp), fun h => ?_⟩
  obtain ⟨q, i, p⟩ := rks_eq_rows.1 (within_iff_rks.1 h).2
  lift q to Matrix ι ι (𝒪 E) using by simpa using p
  have i : a * q = 1 := val_inj.1 (by rwa [val_mul, val_one])
  exact ⟨⟨_, _, i, Mx.mul_eq_one_comm i⟩, rfl⟩

end

variable {a : Matrix ι κ E} {b : Matrix κ μ E}

open MeasureTheory in
theorem exists_continuous_lenTo (c : K →ᵣ R) (a : Matrix ι κ R) (s : ℝ) :
    ∃ f : C(Pt R, ℝ), ∀ (E : Type) [VField E] (x : R →ᵣ 𝒪 E), Mx.lenTo s (val (a.map x)) = f x.pt := by
  obtain ⟨n, b, -, h⟩ := exists_rks_ring c a
  have : Continuous fun x : Pt R => x.lenTo s b := (continuous_apply_apply s b).comp continuous_induced_dom
  refine ⟨⟨fun x => n * x.lenTo s b + ∫ _ in Set.Ioc 0 s, (card ι - n : ℝ), by fun_prop⟩, fun E _ x => ?_⟩
  simp only [ContinuousMap.coe_mk, NHom.lenTo_pt, lenTo, Mx.lenTo, h]
  rw [← integral_const_mul, ← integral_add ((integrable (QuaternionForms.monotone_rks _) _).const_mul _) (integrable_const _)]
  congr; ext; ring

end QuaternionForms.Mx
