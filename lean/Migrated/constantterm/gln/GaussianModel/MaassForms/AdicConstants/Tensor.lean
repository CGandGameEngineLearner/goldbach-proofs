-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.AdicConstants.Kernel

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix GaussianFoundations Set Module
open Fintype (card)
open scoped Kronecker

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {α β γ : σ → Type*} {P Q : Cond E ι} {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) (R : Chart ι) (R' : Chart κ)

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (e : m ↪ n)

variable (E) in
def incl : Matrix n m E := submatrix 1 id e

@[simp] theorem incl_transpose_mulVec (x) : (incl E e)ᵀ *ᵥ x = fun u => x (e u) := by ext; simp [incl, mulVec, dotProduct, Matrix.one_apply]

@[simp] theorem incl_mulVec (x) : incl E e *ᵥ x = Function.extend e x 0 := by
  classical
  ext u; obtain ⟨u, rfl⟩ | h := em (∃ v, e v = u)
  · simp [incl, mulVec, dotProduct, Matrix.one_apply, e.injective.extend_apply]
  · simp [incl, mulVec, dotProduct, Matrix.one_apply, h, fun v => Ne.symm (not_exists.1 h v)]

theorem incl_conj (a : Matrix m m E) (u v) : (incl E e * a * (incl E e)ᵀ) u v = Function.extend e (fun v => Function.extend e (a · v) 0 u) 0 v := by
  simp only [← incl_mulVec, Matrix.mul_apply, mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

theorem norm_extend_le {x : m → E} {r : ℝ} (p : 0 ≤ r) (h : ∀ u, ‖x u‖ ≤ r) (u) : ‖Function.extend e x 0 u‖ ≤ r := by
  rw [Function.extend_def]; split; exacts [h _, by simpa]

end

section
variable (e : ∀ i, κ i ↪ ι i)

def _root_.Maass.Chart.Inside (R' : Chart κ) (R : Chart ι) (e : ∀ i, κ i ↪ ι i) : Prop := ∀ i u v x y, R'.Links u v x y ↔ R.Links (e i u) (e i v) x y

theorem _root_.Maass.Chart.comap_inside : (R.comap e).Inside R e := fun _ _ _ _ _ => .rfl

theorem bounded_incl [∀ i, DecidableEq (ι i)] : Bounded fun i => incl E (e i) := Bounded.one.submatrix ..

theorem Bounded.conj [∀ i, DecidableEq (ι i)] {a : ∀ i, Matrix (κ i) (κ i) E} (h : Bounded a) : Bounded fun i => incl E (e i) * a i * (incl E (e i))ᵀ :=
  ((bounded_incl e).mul h).mul (bounded_incl e).transpose

@[simp] theorem null_extend {x : ∀ i, κ i → E} : (Null fun i => Function.extend (e i) (x i) 0) ↔ Null x := by
  classical
  exact ⟨fun h => by simpa only [(e _).injective.extend_apply] using h.comp (e ·), fun h C => (h C).mono fun _ => norm_extend_le _ (Real.exp_nonneg _)⟩

variable {R R' e} in
theorem op_inside [∀ i, DecidableEq (ι i)] (h : R'.Inside R e) {a} (b : Bounded a) : 𝒜.op R' a = 𝒜.op R fun i => incl E (e i) * a i * (incl E (e i))ᵀ := by
  rw [op_eq _ _ b, op_eq _ _ (b.conj e)]
  refine congrArg _ (Chart.kernel_eq (e ·) h (by simp [incl_conj, (e _).injective.extend_apply]) fun i u v n => ?_)
  constructor <;> refine by_contra fun h : ¬∃ _, _ => n ?_ <;> simp [incl_conj, Function.extend_def, h]

variable {R R' e} in
theorem ker_inside_le (h : R'.Inside R e) (P) : 𝒜.ker R' P ≤ 𝒜.ker R fun x => P fun i u => x i (e i u) := (ker_le_iff ..).2 fun Y w => by
  classical
  obtain ⟨p, proj⟩ := exists_isProj Y
  have k i : IsProj ((Y i).map (incl E (e i)).mulVecLin) (incl E (e i) * p i * (incl E (e i))ᵀ) :=
    ⟨fun u v => incl_conj _ (p i) u v ▸ norm_extend_le _ zero_le_one (fun _ => norm_extend_le _ zero_le_one ((proj i).norm_le · _) _) _,
      fun x => ⟨_, (proj i).mem ((incl E (e i))ᵀ *ᵥ x), by simp only [← mulVec_mulVec]; rfl⟩,
      by simp +contextual [← mulVec_mulVec, (e _).injective.extend_apply, (proj i).fix]⟩
  rw [sub_eq _ _ proj, op_inside 𝒜 h (bounded_proj proj), ← sub_eq _ _ k]
  exact sub_le_ker _ _ fun x m k => w _ (m.comp (e ·)) fun i => by obtain ⟨y, m, k⟩ := k i; simpa [← k, (e _).injective.extend_apply]

theorem tendsto_top_comap : Tendsto (fun i => rk (𝒜.top R) * (card (κ i) / card (ι i))) σ.𝒰 (𝓝 (rk (𝒜.top (R.comap e)))) := by
  classical
  have (i : σ) : coords E (Finset.univ.map (e i)) = incl E (e i) * (1 : Matrix (κ i) (κ i) E) * (incl E (e i))ᵀ := ext_iff_mulVec.2 fun x => funext fun u => by
    obtain ⟨u, rfl⟩ | h := em (∃ v, e i v = u) <;> simp [← mulVec_mulVec, coords, mulVec_diagonal, (e _).injective.extend_apply, *]
  rw [top_eq 𝒜 (R.comap e), op_inside 𝒜 (R.comap_inside e) .one]
  simpa only [this, Finset.card_map, Finset.card_univ] using tendsto_coords 𝒜 R fun i => Finset.univ.map (e i)

end

theorem exists_chart (h : σ.Poly fun i => card (ι i)) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) {S : Set Site} (c : S.Countable) :
    ∃ R : Chart ι, Disjoint S R.sites ∧ 𝒜.top R = ⊤ := by
  classical
  obtain ⟨⟨j, h⟩, j', base⟩ := And.intro (Scale.Poly.N.mul h) σ.le_base
  obtain ⟨u, inj, new⟩ := Site.exists_new (Fin (j' * j)) c
  let T := Finset.univ.map ⟨u, inj⟩
  let d i := card (T → Fin (σ.base i))
  have e i : ι i × Fin (d i / card (ι i)) ↪ (T → Fin (σ.base i)) :=
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_div_le ..)).some
  have full : 𝒜.top (.full σ T) = ⊤ := by rw [top_eq, op_eq _ _ .one, Chart.kernel_full_one, 𝒜.act_unit]; simp
  refine ⟨((Chart.full σ T).comap e).fst, by simpa [disjoint_right, T], eq_of_le_of_rk_le le_top ?_⟩
  rw [top_eq, op_eq _ _ .one, Chart.kernel_fst_one, ← op_eq _ _ .one, ← top_eq, show rk (⊤ : k.Sub Unit) = 1 - 0 by simp]
  refine le_of_tendsto_of_tendsto (σ.tendsto_cast.inv_tendsto_atTop.const_sub 1) (tendsto_top_comap 𝒜 _ e) ?_
  filter_upwards [h, base, n] with i h base n
  have big : (σ.N i * card (ι i) : ℝ) ≤ d i := mod_cast h.trans (by simpa [d, T, pow_mul, -Finset.mem_map] using Nat.pow_le_pow_left base j)
  have div : (d i : ℝ) < card (ι i) * ((d i / card (ι i) : ℕ) + 1) := mod_cast Nat.lt_mul_div_succ _ Fintype.card_pos
  have p := σ.N_pos i
  rw [full, rk_top, Nat.card_unique, Nat.cast_one, one_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, le_div_iff₀ (big.trans_lt' (by positivity))]
  rw [← le_inv_mul_iff₀ (by positivity)] at big
  change (1 - (σ.N i : ℝ)⁻¹) * _ ≤ _; linarith

section
variable (d : Disjoint R.sites R'.sites) {a : ∀ i, Matrix (α i) (ι i) E} {b : ∀ i, Matrix (β i) (κ i) E} {x : ∀ i, ι i × κ i → E}

theorem kronecker_mulVec_apply {m n m' n' : Type*} [Fintype n] [Fintype n'] (a : Matrix m n E) (b : Matrix m' n' E) (x u) :
    (a ⊗ₖ b *ᵥ x) u = (a *ᵥ fun v => b u.2 ⬝ᵥ fun w => x (v, w)) u.1 := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem Kills.swap (h : Kills (fun i => a i ⊗ₖ b i) x) : Kills (fun i => b i ⊗ₖ a i) fun i u => x i u.swap :=
  (Null.comp h fun _ => Prod.swap).congr (.of_forall fun i => funext fun u => Fintype.sum_equiv (.prodComm ..) _ _ (by simp [mul_comm]))

theorem Kills.left {c : ∀ i, Matrix (γ i) (ι i) E} (h : Kills (fun i => a i ⊗ₖ b i) x) (m : Moderate x) (hb : Bounded b)
    (l : ∀ x, Moderate x → Kills a x → Kills c x) : Kills (fun i => c i ⊗ₖ b i) x := fun C => by
  refine (uniformly (S := fun i (y : ι i → E) => y = 0 ∨ ∃ u, y = fun v => b i u ⬝ᵥ fun w => x i (v, w))
    (p := fun i y => ∀ u, ‖(c i *ᵥ y) u‖ ≤ Real.exp (C * σ.N i)) (by simp) fun y s => l y ?_ (Null.mono h 0 (.of_forall fun i r p l v => ?_)) C).mono
      fun i h u => (congrArg _ (kronecker_mulVec_apply (c i) (b i) (x i) u)).trans_le (h _ (.inr ⟨_, rfl⟩) _)
  · obtain ⟨D, hb⟩ := hb
    refine m.mono D (hb.mono fun i h r p l v => ?_)
    obtain e | ⟨u, e⟩ := s i <;> rw [e]; exacts [by simp; positivity, norm_dotProduct_le (Real.exp_nonneg _) p.le (h u) fun _ => l _]
  obtain e | ⟨u, e⟩ := s i; exacts [by simp [e, p.le], by simpa [e, kronecker_mulVec_apply] using l (v, u)]

theorem op_kronecker {a : ∀ i, Matrix (ι i) (ι i) E} {b : ∀ i, Matrix (κ i) (κ i) E} (h : Bounded a) (h' : Bounded b) :
    (𝒜.op (R.tens R' d) fun i => a i ⊗ₖ b i) = 𝒜.op R a * 𝒜.op R' b := by
  rw [op_eq _ _ h, op_eq _ _ h', op_eq _ _ (h.kronecker h'), 𝒜.act_tens R R' d h h']

theorem top_tens : 𝒜.top (R.tens R' d) = 𝒜.top R ⊓ 𝒜.top R' := by
  classical
  have := op_kronecker 𝒜 R R' d .one .one
  simp only [one_kronecker_one] at this
  rw [top_eq, this]; exact (Lin.Map.image_comp ..).trans (image_of_indep (On.indep (on_op ..) (on_top ..) (by simpa)))

end

end Maass.Adic
