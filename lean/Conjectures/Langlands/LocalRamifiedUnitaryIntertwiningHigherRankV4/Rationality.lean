import Conjectures.Langlands.LocalRamifiedUnitaryIntertwiningHigherRankV4.Geometry

/- Rank-free version of the diagonal dilation in v2 Rationality. -/
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
section Contraction
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}

set_option maxHeartbeats 3800000 in
def torus (n : ℕ) (a : K) (i : Fin (n + 2)) : K :=
  if i.val = 0 then a⁻¹ else if i.val = n + 1 then a else 1
set_option maxHeartbeats 3800000 in
theorem parabolic_of_diagonal {m : bigU σ n} {d : Fin (n+2) → K}
    (he : m.val.val = diagonal d) : m ∈ parabolic σ n := by
  apply Subgroup.subset_closure
  intro i hi
  rw [he]
  exact diagonal_apply_ne _ (fun e => by subst i; exact Nat.lt_irrefl 0 hi)

set_option maxHeartbeats 3800000 in
theorem diagonal_inverse {m : bigU σ n} {d : Fin (n+2) → K}
    (he : m.val.val = diagonal d) :
    (m⁻¹).val.val = diagonal (fun i => (d i)⁻¹) := by
  have hnz (i) : d i ≠ 0 := by
    have hu := congrArg (fun A => A i i) m.val.val_inv
    change (m.val.val * m.val.inv) i i = (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i i at hu
    rw [he, diagonal_mul, Matrix.one_apply_eq] at hu
    exact left_ne_zero_of_mul (hu.trans_ne one_ne_zero)
  have hprod : m.val.val * diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [he, diagonal_mul_diagonal]
    simp [hnz, diagonal_one]
  change m.val.inv = _
  calc
    _ = m.val.inv * (m.val.val * diagonal (fun i => (d i)⁻¹)) := by rw [hprod, mul_one]
    _ = _ := by rw [← mul_assoc, m.val.inv_val, one_mul]

set_option maxHeartbeats 3800000 in
theorem conjugate_root {m : bigU σ n} {d : Fin (n+2) → K}
    (he : m.val.val = diagonal d) {u : bigU σ n} (hu : u ∈ unip σ n) :
    m * u * m⁻¹ ∈ unip σ n := by
  have hm := parabolic_of_diagonal he
  induction hu using Subgroup.closure_induction with
  | mem u h =>
    obtain ⟨hp, hd, hoff⟩ := h
    apply Subgroup.subset_closure
    refine ⟨(parabolic σ n).mul_mem ((parabolic σ n).mul_mem hm hp)
      ((parabolic σ n).inv_mem hm), ?_, ?_⟩
    swap
    · intro i j hij
      change (m.val.val * u.val.val * (m⁻¹).val.val) (mid n i) (mid n j) = 0
      rw [he, diagonal_inverse he, mul_diagonal, diagonal_mul, hoff _ _ hij, mul_zero, zero_mul]
    intro i
    change (m.val.val * u.val.val * (m⁻¹).val.val) i i = 1
    have hprod := congrArg (fun A => A i i) m.val.val_inv
    change (m.val.val * (m⁻¹).val.val) i i = (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i i at hprod
    rw [he, diagonal_mul, Matrix.one_apply_eq] at hprod
    rw [he, diagonal_inverse he, mul_diagonal, diagonal_mul, hd, mul_one]
    rw [diagonal_inverse he, diagonal_apply_eq] at hprod
    exact hprod
  | one => simp
  | mul u v _ _ h₁ h₂ =>
    rw [show m * (u*v) * m⁻¹ = (m*u*m⁻¹)*(m*v*m⁻¹) by group]
    exact (unip σ n).mul_mem h₁ h₂
  | inv u _ h =>
    rw [show m * u⁻¹ * m⁻¹ = (m*u*m⁻¹)⁻¹ by group]
    exact (unip σ n).inv_mem h

set_option maxHeartbeats 3800000 in
def Dilates (e : unip σ n ≃* unip σ n) : Prop :=
  ∀ (u : unip σ n) (i j : Fin (n+2)), (e u).val.val.val i j =
    torus n (tpow k K 1)⁻¹ i * u.val.val.val i j * (torus n (tpow k K 1)⁻¹ j)⁻¹

set_option maxHeartbeats 3800000 in
theorem dilation_data (σ : K ≃ₐ[LaurentSeries k] K) :
    ∃ (m : bigU σ n) (e : unip σ n ≃* unip σ n),
      m.val.val = diagonal (torus n (tpow k K 1)⁻¹) ∧
      (∀ u, (e u).val = m*u.val*m⁻¹) ∧ Dilates e := by
  let b := (tpow k K 1)⁻¹
  have hb : b ≠ 0 := inv_ne_zero (tpow_ne k K 1)
  have hs : σ b = b := by unfold b; rw [map_inv₀, show σ (tpow k K 1) = tpow k K 1 from σ.commutes _]
  let d := torus n b
  have hne (i) : d i ≠ 0 := by unfold d torus; split_ifs <;> simp [hb]
  let M : Matrix.GeneralLinearGroup (Fin (n+2)) K :=
    ⟨diagonal d, diagonal (fun i => (d i)⁻¹), by
      rw [diagonal_mul_diagonal]; simp [hne, diagonal_one], by
      rw [diagonal_mul_diagonal]; simp [hne, diagonal_one]⟩
  have hM : M ∈ bigU σ n := by
    apply Subgroup.subset_closure
    change ((diagonal d).map σ).transpose * form n K * diagonal d = form n K
    rw [diagonal_map (map_zero σ), diagonal_transpose]
    ext i j
    rw [mul_diagonal, diagonal_mul, form, Matrix.of_apply]
    by_cases hij : i.val + j.val = n+1
    · simp only [hij, ↓reduceIte, mul_one]
      unfold d torus
      split_ifs <;> first | omega | simp [hs, hb]
    · simp [hij]
  let m : bigU σ n := ⟨M, hM⟩
  have hm : m.val.val = diagonal d := rfl
  let E : unip σ n ≃* unip σ n := {
    toFun := fun u => ⟨m*u.val*m⁻¹, conjugate_root hm u.property⟩
    invFun := fun u => ⟨m⁻¹*u.val*(m⁻¹)⁻¹, conjugate_root (diagonal_inverse hm) u.property⟩
    left_inv := by intro x; apply Subtype.ext; dsimp only; group
    right_inv := by intro x; apply Subtype.ext; dsimp only; group
    map_mul' := by intro x y; apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
  refine ⟨m, E, hm, fun _ => rfl, fun u i j => ?_⟩
  change (m.val.val * u.val.val.val * (m⁻¹).val.val) i j = _
  rw [hm, diagonal_inverse hm, mul_diagonal, diagonal_mul]

set_option maxHeartbeats 3800000 in
theorem dilation (σ : K ≃ₐ[LaurentSeries k] K) :
    ∃ e : unip σ n ≃* unip σ n, Dilates e := by
  obtain ⟨_, e, _, _, he⟩ := dilation_data (n := n) σ
  exact ⟨e, he⟩

set_option maxHeartbeats 3800000 in
theorem tpow_zero (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] :
    tpow k K 0 = 1 := by simp [tpow, ← HahnSeries.C_apply]

noncomputable abbrev rootLevel (σ : K ≃ₐ[LaurentSeries k] K) (n l : ℕ) : Subgroup (unip σ n) :=
  (congruence σ n (tpow k K l)).comap (unip σ n).subtype
set_option maxHeartbeats 3800000 in
theorem near_integral {g : bigU σ n} {r : K} (hr : r ∈ ints k K) (hg : Near r g) (i j) :
    g.val.val i j ∈ ints k K := by
  have h := (hg i j).mem hr
  rw [Matrix.sub_apply] at h
  have h' : (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i j ∈ ints k K := by
    rw [Matrix.one_apply]; split <;> simp
  simpa only [sub_add_cancel] using (ints k K).add_mem h h'
variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] [Fintype k]
set_option maxHeartbeats 3800000 in
theorem eventually_deep (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (x : K) (l : ℕ) :
    ∃ m : ℕ, ∀ i ≥ m, Deep k (tpow k K l) (tpow k K i * x) := by
  have h : ∃ j, tpow k K j * x ∈ ints k K := by
    by_cases hx : x ∈ ints k K
    · exact ⟨0, (ints k K).mul_mem (tpow_mem _ _ _) hx⟩
    have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact Subring.zero_mem _)
    obtain ⟨j, _, v, hv, he⟩ := depth_power
      ((integral_or_inv hdeg σ hσ x).resolve_left hx) (inv_ne_zero hx0)
    refine ⟨j, ?_⟩
    rw [he, mul_comm _ v, mul_assoc, inv_mul_cancel₀ hx0, mul_one]; exact hv
  obtain ⟨j, hj⟩ := h
  refine ⟨l+j, fun i hi => ?_⟩
  obtain ⟨b, hb, he⟩ := tpow_dvd (k := k) (K := K) hi
  rw [he, tpow_add]
  exact ⟨b * (tpow k K j * x), (ints k K).mul_mem hb hj, by ring⟩


end Contraction
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
theorem one_inner : innerBlock (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) = 1 := by
  ext i j
  simp only [innerBlock,Matrix.submatrix_apply,Matrix.one_apply,mid_inj]

set_option maxHeartbeats 3800000 in
theorem radical_shape {u : bigU σ n} (hu : u ∈ unip σ n) :
    u ∈ parabolic σ n ∧ u.val.val 0 0 = 1 ∧ innerBlock u.val.val = 1 := by
  induction hu using Subgroup.closure_induction with
  | mem u h =>
    obtain ⟨hp,hd,ho⟩ := h
    refine ⟨hp,hd _,?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      exact (hd _).trans (Matrix.one_apply_eq _).symm
    · exact (ho _ _ hij).trans (Matrix.one_apply_ne hij).symm
  | one =>
    exact ⟨(parabolic σ n).one_mem, Matrix.one_apply_eq _, one_inner⟩
  | mul u v _ _ hu hv =>
    refine ⟨(parabolic σ n).mul_mem hu.1 hv.1,?_,?_⟩
    · rw [mul_first _ _ (parabolic_col hv.1), hu.2.1,hv.2.1,mul_one]
    · rw [parabolic_block_mul hu.1 hv.1, hu.2.2,hv.2.2,Matrix.one_mul]
  | inv u _ hu =>
    have he := (parabolic σ n).inv_mem hu.1
    refine ⟨he,?_,?_⟩
    · have hh := mul_first u⁻¹ u (parabolic_col hu.1) 0
      rw [inv_mul_cancel, hu.2.1, mul_one, Subgroup.coe_one, Units.val_one, Matrix.one_apply_eq] at hh
      exact hh.symm
    · have hh := parabolic_block_mul he hu.1
      rw [inv_mul_cancel, Subgroup.coe_one, Units.val_one, one_inner, hu.2.2, Matrix.mul_one] at hh
      exact hh.symm

set_option maxHeartbeats 3800000 in
theorem radical_diag (u : unip σ n) (i : Fin (n+2)) :
    u.val.val.val i i = 1 := by
  obtain ⟨hp,ha,hb⟩ := radical_shape u.property
  rcases cases3 i with rfl | rfl | ⟨i,rfl⟩
  · exact ha
  · simpa only [ha,map_one,one_mul] using corners hp
  · change innerBlock u.val.val.val i i = 1
    rw [hb,Matrix.one_apply_eq]

set_option maxHeartbeats 3800000 in
theorem radical_off (u : unip σ n) {i j : Fin (n+2)} (hij : i ≠ j)
    (hi : i ≠ 0) (hj : j ≠ far n) : u.val.val.val i j = 0 := by
  obtain ⟨hp,_,hb⟩ := radical_shape u.property
  rcases cases3 i with rfl | rfl | ⟨a,rfl⟩
  · exact (hi rfl).elim
  · exact last_off hp hj
  rcases cases3 j with rfl | rfl | ⟨b,rfl⟩
  · exact parabolic_col hp _ (Nat.succ_pos _)
  · exact (hj rfl).elim
  change innerBlock u.val.val.val a b = 0
  rw [hb,Matrix.one_apply_ne (fun h => hij (congrArg (mid n) h))]

set_option maxHeartbeats 3800000 in
theorem near_compact {g : bigU σ n} {r : K} (hr : r ∈ ints k K) (hg : Near r g) :
    g ∈ bigK σ n := by
  obtain ⟨h,hh,he⟩ := compact_of_gram (gram_big g) (near_integral hr hg)
  have e : h = g := Subtype.ext (Units.ext he)
  exact e ▸ hh

set_option maxHeartbeats 3800000 in
def offset (u : unip σ n) (i j : Fin (n+2)) := (u.val.val.val - 1) i j

set_option maxHeartbeats 3800000 in
def speed (i j : Fin (n+2)) : ℕ := if i = 0 ∧ j = far n then 2 else 1

variable {e : unip σ n ≃* unip σ n}

set_option maxHeartbeats 3800000 in
theorem Dilates.step (he : Dilates e) (u : unip σ n) (i j : Fin (n+2)) :
    offset (e u) i j = tpow k K (speed i j) * offset u i j := by
  by_cases hij : i = j
  · subst j
    simp only [offset, Matrix.sub_apply, Matrix.one_apply_eq, radical_diag, sub_self, mul_zero]
  rw [offset,offset,Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_ne hij,
      sub_zero,sub_zero,he]
  have aux (a : Fin n) : torus n (tpow k K 1)⁻¹ (mid n a) = 1 := by
    simp [torus,mid,a.isLt.ne]
  have oa : torus n (tpow k K 1)⁻¹ 0 = tpow k K 1 := by simp [torus]
  have ob : torus n (tpow k K 1)⁻¹ (far n) = (tpow k K 1)⁻¹ := by simp [torus,far]
  by_cases hi : i = 0
  · subst i
    rcases cases3 j with rfl | rfl | ⟨a,rfl⟩
    · exact (hij rfl).elim
    · simp only [speed, and_self, ↓reduceIte, oa, ob, inv_inv]
      rw [show tpow k K 2 = _ from tpow_add k K 1 1]
      ring
    · simp [oa,aux,speed]
  by_cases hj : j = far n
  · subst j
    rcases cases3 i with rfl | rfl | ⟨a,rfl⟩
    · exact (hi rfl).elim
    · exact (hij rfl).elim
    · simp [aux,ob,speed,mul_comm]
  rw [radical_off u hij hi hj,mul_zero,mul_zero,zero_mul]

set_option maxHeartbeats 3800000 in
theorem Dilates.iter (he : Dilates e) (u : unip σ n) (i j : Fin (n+2)) (s : ℕ) :
    offset (e^[s] u) i j = tpow k K (s * speed i j) * offset u i j := by
  induction s with
  | zero => rw [zero_mul, tpow_zero, one_mul]; rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', he.step, ih, Nat.succ_mul, add_comm, tpow_add, mul_assoc]

set_option maxHeartbeats 3800000 in
theorem rootLevel_iff (u : unip σ n) (l : ℕ) :
    u ∈ rootLevel σ n l ↔ ∀ i j, Deep k (tpow k K l) (offset u i j) :=
  ⟨fun h => (show u.val ∈ congruence σ n (tpow k K l) from h).2,
    fun h => ⟨near_compact (tpow_mem k K l) (g := u.val) h,h⟩⟩

set_option maxHeartbeats 3800000 in
theorem Dilates.into (he : Dilates e) (l : ℕ) :
    (rootLevel σ n l).map e.toMonoidHom ≤ rootLevel σ n l := by
  rintro _ ⟨u, hu, rfl⟩
  change e u ∈ rootLevel σ n l
  refine (rootLevel_iff _ _).mpr fun i j => ?_
  rw [he.step]
  exact ((rootLevel_iff _ _).mp hu i j).mul' (tpow_mem _ _ _)

set_option maxHeartbeats 3800000 in
theorem Dilates.reaches [Fintype k] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (he : Dilates e) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (l : ℕ) (u : unip σ n) :
    ∃ s : ℕ, e^[s] u ∈ rootLevel σ n l := by
  choose r hr using fun i j => eventually_deep hdeg hσ (offset u i j) l
  let s := Finset.univ.sup fun i => Finset.univ.sup (r i)
  refine ⟨s,(rootLevel_iff _ _).mpr fun i j => ?_⟩
  rw [he.iter]
  apply hr i j
  have h : r i j ≤ s := (Finset.le_sup (f := r i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun a => Finset.univ.sup (r a)) (Finset.mem_univ i))
  unfold speed
  split <;> omega

end UnitaryV4
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
section Digits

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

set_option maxHeartbeats 3800000 in
noncomputable def psMap (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] :
    PowerSeries k →+* K :=
  (algebraMap (LaurentSeries k) K).comp (HahnSeries.ofPowerSeries ℤ k)

set_option maxHeartbeats 3800000 in
noncomputable def digit (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] : k →+* K :=
  (psMap k K).comp PowerSeries.C

set_option maxHeartbeats 3800000 in
theorem ps_injective : Function.Injective (psMap k K) :=
  (algebraMap (LaurentSeries k) K).injective.comp HahnSeries.ofPowerSeries_injective

set_option maxHeartbeats 3800000 in
theorem ps_int (x : PowerSeries k) : psMap k K x ∈ ints k K :=
  base_integral ((LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨x, rfl⟩)

set_option maxHeartbeats 3800000 in
theorem ps_X : psMap k K PowerSeries.X = tpow k K 1 := by
  simp [psMap, tpow, HahnSeries.ofPowerSeries_X]

set_option maxHeartbeats 3800000 in
theorem digit_int (x : k) : digit k K x ∈ ints k K := ps_int (PowerSeries.C x)

set_option maxHeartbeats 3800000 in
theorem fixed_series (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) {x : K}
    (hs : σ x = x) (hx : x ∈ ints k K) : ∃ f, psMap k K f = x := by
  let R := LaurentSeries.powerSeries_as_subring k
  let e := LaurentSeries.powerSeriesEquivSubring k
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e
  have : IsFractionRing R (LaurentSeries k) :=
    IsFractionRing.of_ringEquiv_left e.symm (by
      intro a
      exact congrArg (fun b : R => (b : LaurentSeries k)) (e.apply_symm_apply a).symm)
  obtain ⟨y, rfl⟩ := fixed_base hdeg σ hσ hs
  have hy : IsIntegral R y := IsIntegral.tower_bot (algebraMap (LaurentSeries k) K).injective hx
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy
  obtain ⟨f, rfl⟩ := e.surjective z
  exact ⟨f, congrArg (algebraMap (LaurentSeries k) K) hz⟩

set_option maxHeartbeats 3800000 in
theorem tpow_proper (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) :
    ¬ Deep k (tpow k K 1) 1 := by
  rintro ⟨y, hy, he⟩
  have ht : σ (tpow k K 1) = tpow k K 1 := σ.commutes _
  have hsy : σ y = y := by
    apply mul_left_cancel₀ (tpow_ne k K 1)
    rw [← ht, ← map_mul, ht, ← he, map_one]
  obtain ⟨f, rfl⟩ := fixed_series hdeg σ hσ hsy hy
  have hf : (1 : PowerSeries k) = PowerSeries.X * f :=
    ps_injective (K := K) (by rw [map_one, map_mul, ps_X]; exact he)
  simpa using congrArg PowerSeries.constantCoeff hf

set_option maxHeartbeats 3800000 in
theorem Deep.cancel {b r x : K} (hb : b ≠ 0) :
    Deep k (b*r) (b*x) ↔ Deep k r x := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, mul_left_cancel₀ hb (he.trans (mul_assoc _ _ _))⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (mul_assoc _ _ _).symm⟩

set_option maxHeartbeats 3800000 in
theorem Deep.product {d r x y : K} (hx : Deep k d x) (hy : Deep k r y) :
    Deep k (d*r) (x*y) := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨v*w, (ints k K).mul_mem hv hw, by ring⟩

set_option maxHeartbeats 3800000 in
theorem primitive_trace_aux (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    (m : ℕ) {x : K} (hx : x ∈ ints k K) (hx0 : x ≠ 0)
    (hsx : σ x = -x) (hd : Deep k x (tpow k K m)) :
    ∃ b ∈ ints k K, b ≠ 0 ∧ σ b = -b ∧ ¬ Deep k (tpow k K 1) b := by
  induction m generalizing x with
  | zero =>
    refine ⟨x, hx, hx0, hsx, fun h => tpow_proper hdeg σ hσ ?_⟩
    rw [tpow_zero] at hd
    exact h.trans hd
  | succ m ih =>
    by_cases h : Deep k (tpow k K 1) x
    · obtain ⟨y, hy, rfl⟩ := h
      have hsy : σ y = -y := by
        apply mul_left_cancel₀ (tpow_ne k K 1)
        rw [map_mul, show σ (tpow k K 1) = tpow k K 1 from σ.commutes _, ← mul_neg] at hsx
        exact hsx
      rw [Nat.add_comm m 1, tpow_add] at hd
      exact ih hy (right_ne_zero_of_mul hx0) hsy ((Deep.cancel (tpow_ne k K 1)).mp hd)
    · exact ⟨x, hx, hx0, hsx, h⟩

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

set_option maxHeartbeats 3800000 in
theorem primitive_trace [Fintype k] (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) :
    ∃ b ∈ ints k K, b ≠ 0 ∧ σ b = -b ∧ ¬ Deep k (tpow k K 1) b := by
  have hn : ∃ x : K, σ x ≠ x := by
    by_contra! h
    apply hσ
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hn
  have hy : ∃ y ∈ ints k K, σ y ≠ y := by
    rcases integral_or_inv hdeg σ hσ x with h | h
    · exact ⟨x, h, hx⟩
    · exact ⟨x⁻¹, h, by rw [map_inv₀, Ne, inv_inj]; exact hx⟩
  obtain ⟨y, hy, hsy⟩ := hy
  have hi := (ints k K).sub_mem (conjugate_integral σ hy) hy
  have hz := sub_ne_zero.mpr hsy
  obtain ⟨m, _, hm⟩ := depth_power hi hz
  exact primitive_trace_aux hdeg σ hσ m hi hz
    (by rw [map_sub, aut_involutive hdeg σ, neg_sub]) hm

set_option maxHeartbeats 3800000 in
theorem primitive_ratio (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {b x : K} (hb : ¬ Deep k (tpow k K 1) b) (hx : x ∈ ints k K)
    (hs : σ (x/b) = x/b) : x/b ∈ ints k K := by
  rcases integral_or_inv hdeg σ hσ (x/b) with h | h
  · exact h
  have hs' : σ (x/b)⁻¹ = (x/b)⁻¹ := by rw [map_inv₀, hs]
  obtain ⟨f, hf⟩ := fixed_series hdeg σ hσ hs' h
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact Subring.zero_mem _
  by_cases hunit : IsUnit f
  · obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hunit
    have hg' : psMap k K g = x/b := by
      rw [← inv_inv (x/b), ← hf]
      exact (inv_eq_of_mul_eq_one_right (by rw [← map_mul, hg, map_one])).symm
    rw [← hg']; exact ps_int _
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hunit
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hunit
  exfalso
  apply hb
  refine ⟨_, (ints k K).mul_mem (ps_int g) hx, ?_⟩
  rw [← mul_assoc, ← ps_X, ← map_mul, ← hg, hf, inv_div, div_mul_cancel₀ _ hx0]

set_option maxHeartbeats 3800000 in
theorem digit_decompose (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {b x : K} (hb : ¬ Deep k (tpow k K 1) b) (hx : x ∈ ints k K)
    (hs : σ (x/b) = x/b) (hbi : b ∈ ints k K) :
    ∃ c : k, Deep k (tpow k K 1) (x - b * digit k K c) := by
  have hb0 : b ≠ 0 := fun h => hb (by rw [h]; exact Deep.zero _)
  obtain ⟨f, hf⟩ := fixed_series hdeg σ hσ hs (primitive_ratio hdeg σ hσ hb hx hs)
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (f - PowerSeries.C f.constantCoeff) = 0 by simp)
  refine ⟨f.constantCoeff, _, (ints k K).mul_mem hbi (ps_int g), ?_⟩
  rw [mul_left_comm (tpow k K 1) b, ← ps_X, ← map_mul, ← hg, map_sub, hf, mul_sub,
    mul_div_cancel₀ _ hb0]
  rfl

end Digits

section Residue

variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]

noncomputable abbrev AtDepth (k : Type) [Field k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] (l : ℕ) (x : K) := Deep k (tpow k K l) x

set_option maxHeartbeats 3800000 in
theorem deep_shrink {l m : ℕ} {x : K} (h : l ≤ m) (hx : AtDepth k m x) : AtDepth k l x :=
  (tpow_dvd h).trans hx

set_option maxHeartbeats 3800000 in
theorem deep_cancel {l m : ℕ} {x : K} :
    AtDepth k (l+m) (tpow k K l*x) ↔ AtDepth k m x := by
  unfold AtDepth
  rw [tpow_add]
  exact Deep.cancel (tpow_ne k K l)

set_option maxHeartbeats 3800000 in
theorem deep_prod {l m : ℕ} {x y : K} (hx : AtDepth k l x) (hy : AtDepth k m y) :
    AtDepth k (l+m) (x*y) := by
  unfold AtDepth
  rw [tpow_add]
  exact hx.product hy

set_option maxHeartbeats 3800000 in
theorem digit_unique {b : K} (hb : ¬ AtDepth k 1 b) {x y : k}
    (he : AtDepth k 1 (b*digit k K x - b*digit k K y)) : x = y := by
  by_contra hn
  rw [← mul_sub, ← map_sub] at he
  apply hb
  have h := he.mul (digit_int (K := K) (x-y)⁻¹)
  rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hn), map_one, mul_one] at h
  exact h

set_option maxHeartbeats 3800000 in
noncomputable def centralRep (b : K) (p : k × k) :=
  b * digit k K p.1 + tpow k K 1 * (b * digit k K p.2)

set_option maxHeartbeats 3800000 in
noncomputable def horizontalRep (b : K) (p : k × k) :=
  digit k K p.1 + b * digit k K p.2

set_option maxHeartbeats 3800000 in
theorem central_int {b : K} (hb : b ∈ ints k K) (p : k × k) :
    centralRep b p ∈ ints k K :=
  (ints k K).add_mem ((ints k K).mul_mem hb (digit_int _))
    ((ints k K).mul_mem (tpow_mem _ _ _) ((ints k K).mul_mem hb (digit_int _)))

set_option maxHeartbeats 3800000 in
theorem horizontal_int {b : K} (hb : b ∈ ints k K) (p : k × k) :
    horizontalRep b p ∈ ints k K :=
  (ints k K).add_mem (digit_int _) ((ints k K).mul_mem hb (digit_int _))

set_option maxHeartbeats 3800000 in
theorem digit_fixed (σ : K ≃ₐ[LaurentSeries k] K) (x : k) : σ (digit k K x) = digit k K x :=
  σ.commutes _

set_option maxHeartbeats 3800000 in
theorem tpow_fixed (σ : K ≃ₐ[LaurentSeries k] K) (m : ℕ) :
    σ (tpow k K m) = tpow k K m := σ.commutes _

set_option maxHeartbeats 3800000 in
theorem central_trace (σ : K ≃ₐ[LaurentSeries k] K) {b : K} (hs : σ b = -b) (p : k × k) :
    σ (centralRep b p) = -centralRep b p := by
  simp only [centralRep, map_add, map_mul, hs, digit_fixed, tpow_fixed]
  ring

set_option maxHeartbeats 3800000 in
theorem central_unique {b : K} (hi : b ∈ ints k K) (hb : ¬ AtDepth k 1 b)
    {p q : k × k} (he : AtDepth k 2 (centralRep b p - centralRep b q)) : p = q := by
  have hh : AtDepth k 1 (tpow k K 1 * (b*digit k K p.2 - b*digit k K q.2)) :=
    (Deep.self _).mul ((ints k K).sub_mem ((ints k K).mul_mem hi (digit_int _))
      ((ints k K).mul_mem hi (digit_int _)))
  have h₁ : p.1 = q.1 := by
    apply digit_unique hb
    convert (deep_shrink (by decide : 1 ≤ 2) he).sub hh using 1
    unfold centralRep
    ring
  apply Prod.ext h₁
  apply digit_unique hb
  apply (deep_cancel (l := 1) (m := 1)).mp
  convert he using 1
  unfold centralRep
  rw [h₁]
  ring

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

set_option maxHeartbeats 3800000 in
theorem central_cover (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) {b : K}
    (hi : b ∈ ints k K) (hb : ¬ AtDepth k 1 b) (hs : σ b = -b)
    {x : K} (hx : x ∈ ints k K) (hsx : σ x = -x) :
    ∃ p : k × k, AtDepth k 2 (x - centralRep b p) := by
  obtain ⟨a, y, hy, he⟩ := digit_decompose hdeg σ hσ hb hx
    (by rw [map_div₀, hsx, hs, neg_div_neg_eq]) hi
  have hsy : σ y = -y := by
    have h := congrArg σ he
    rw [map_sub, map_mul, map_mul, tpow_fixed, digit_fixed, hsx, hs] at h
    apply mul_left_cancel₀ (tpow_ne k K 1)
    rw [← h, mul_neg, ← he]
    ring
  obtain ⟨c, hc⟩ := digit_decompose hdeg σ hσ hb hy
    (by rw [map_div₀, hsy, hs, neg_div_neg_eq]) hi
  refine ⟨(a,c), ?_⟩
  change AtDepth k (1+1) (x - (b*digit k K a + tpow k K 1 * (b*digit k K c)))
  rw [← sub_sub, he, ← mul_sub]
  exact deep_cancel.mpr hc

variable [Fintype k]

set_option maxHeartbeats 3800000 in
theorem horizontal_cover (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) {b : K}
    (hi : b ∈ ints k K) (hb : ¬ AtDepth k 1 b) (hs : σ b = -b)
    {x : K} (hx : x ∈ ints k K) :
    ∃ p : k × k, AtDepth k 1 (x - horizontalRep b p) := by
  obtain ⟨h2, hi2⟩ := odd_two (K := K) ho
  let y := (x + σ x) * 2⁻¹
  let z := (x - σ x) * 2⁻¹
  have hy : y ∈ ints k K := (ints k K).mul_mem ((ints k K).add_mem hx (conjugate_integral σ hx)) hi2
  have hz : z ∈ ints k K := (ints k K).mul_mem ((ints k K).sub_mem hx (conjugate_integral σ hx)) hi2
  have hsy : σ y = y := by simp only [y, map_mul, map_add, map_inv₀, map_ofNat, aut_involutive hdeg σ x]; ring
  have hsz : σ z = -z := by simp only [z, map_mul, map_sub, map_inv₀, map_ofNat, aut_involutive hdeg σ x]; ring
  obtain ⟨a, ha⟩ := digit_decompose hdeg σ hσ (tpow_proper hdeg σ hσ) hy
    (by rw [div_one, hsy]) (Subring.one_mem _)
  obtain ⟨c, hc⟩ := digit_decompose hdeg σ hσ hb hz
    (by rw [map_div₀, hsz, hs, neg_div_neg_eq]) hi
  have he : y+z = x := by unfold y z; field_simp; ring
  refine ⟨(a,c), ?_⟩
  convert ha.add hc using 1
  change x - (digit k K a + b*digit k K c) = _
  linear_combination -he

omit [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K] in
set_option maxHeartbeats 3800000 in
theorem horizontal_unique (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) {b : K}
    (hb : ¬ AtDepth k 1 b) (hs : σ b = -b) {p q : k × k}
    (he : AtDepth k 1 (horizontalRep b p - horizontalRep b q)) : p = q := by
  obtain ⟨h2, hi2⟩ := odd_two (K := K) ho
  have h := he.conj σ (tpow_fixed σ 1)
  simp only [horizontalRep, map_sub, map_add, map_mul, digit_fixed, hs] at h
  apply Prod.ext
  · apply digit_unique (tpow_proper hdeg σ hσ)
    convert (he.add h).mul hi2 using 1
    unfold horizontalRep
    field_simp
    ring
  · apply digit_unique hb
    convert (he.sub h).mul hi2 using 1
    unfold horizontalRep
    field_simp
    ring

end Residue
section Counting

set_option maxHeartbeats 3800000 in
theorem quotient_count {G ι : Type} [Group G] {D H : Subgroup G}
    (u : ι → D) (hinj : ∀ i j, (u i : D ⧸ H.subgroupOf D) = u j → i = j)
    (hsurj : ∀ v : D, ∃ i, (u i : D ⧸ H.subgroupOf D) = v) :
    H.relIndex D = Nat.card ι := by
  let f := fun i => (u i : D ⧸ H.subgroupOf D)
  have h : Function.Bijective f := by
    refine ⟨fun {i j} => hinj i j, fun v => ?_⟩
    obtain ⟨i, hi⟩ := hsurj v.out
    exact ⟨i, hi.trans (QuotientGroup.out_eq' v)⟩
  exact (Nat.card_congr (Equiv.ofBijective f h)).symm

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K}

omit [Fintype k] in
set_option maxHeartbeats 3800000 in
theorem scaled_central_cover (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {b : K}
    (hi : b ∈ ints k K) (hb : ¬ AtDepth k 1 b) (hs : σ b = -b)
    {l : ℕ} {z : K} (hz : AtDepth k l z) (he : σ z = -z) :
    ∃ p : k × k, AtDepth k (l+2) (z - tpow k K l * centralRep b p) := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [map_mul, tpow_fixed, ← mul_neg] at he
  obtain ⟨p, hp⟩ := central_cover hdeg σ hσ hi hb hs hx (mul_left_cancel₀ (tpow_ne k K l) he)
  exact ⟨p, by rw [← mul_sub]; exact deep_cancel.mpr hp⟩

end Counting
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
def horizontal (u : unip σ n) := fun i : Fin n => u.val.val.val (mid n i) (far n)
set_option maxHeartbeats 3800000 in
def centerEntry (u : unip σ n) := u.val.val.val 0 (far n)

set_option maxHeartbeats 3800000 in
theorem root_pair (u : unip σ n) :
    σ (centerEntry u) + pairing σ (horizontal u) (horizontal u) + centerEntry u = 0 := by
  have h := gram_big u.val (far n) (far n)
  rw [pair3, radical_diag, map_one, mul_one, one_mul, far_rev, pin, ite_eq_right (zero_ne_far n)] at h
  exact h

set_option maxHeartbeats 3800000 in
theorem top_entry (hi : Function.Involutive σ) (u : unip σ n) (j : Fin n) :
    u.val.val.val 0 (mid n j) = -σ (horizontal u j.rev) := by
  have h := gram_big u.val (mid n j) (far n)
  have e : (fun i => u.val.val.val (mid n i) (mid n j)) = pin j := by
    ext i
    change innerBlock u.val.val.val i j = _
    rw [(radical_shape u.property).2.2, Matrix.one_apply, pin_swap]
    rfl
  rw [pair3, e, left_pin, last_off (radical_shape u.property).1 (mid_ne_far j),
    map_zero, zero_mul, add_zero, radical_diag, mul_one, mid_rev, pin,
    ite_eq_right (mid_ne_far _)] at h
  have f := congrArg σ (eq_neg_of_add_eq_zero_left h)
  rw [hi _, map_neg] at f
  exact f

set_option maxHeartbeats 3800000 in
def fullVector (x : Fin n → K) (z : K) : Fin (n+2) → K :=
  Fin.lastCases 1 (Fin.cases z x)

set_option maxHeartbeats 3800000 in
theorem full_zero (x : Fin n → K) (z : K) : fullVector x z 0 = z := by
  change fullVector x z (Fin.castSucc 0) = z
  simp only [fullVector, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]

set_option maxHeartbeats 3800000 in
theorem full_mid (x : Fin n → K) (z : K) (j : Fin n) :
    fullVector x z (mid n j) = x j := by
  change fullVector x z (Fin.castSucc (Fin.succ j)) = x j
  simp only [fullVector, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]

set_option maxHeartbeats 3800000 in
theorem full_far (x : Fin n → K) (z : K) : fullVector x z (far n) = 1 := by
  simp [fullVector,far]

set_option maxHeartbeats 3800000 in
theorem make_root (hi : Function.Involutive σ) (x : Fin n → K) (z : K)
    (hz : σ z + pairing σ x x + z = 0) :
    ∃ u : unip σ n, horizontal u = x ∧ centerEntry u = z := by
  let v := fullVector x z
  have hv : pairing σ v v = 0 := by
    rw [pair3]
    simp only [v,full_zero,full_far,full_mid,map_one,one_mul,mul_one]
    exact hz
  let A := Matrix.of fun i j : Fin (n+2) => shearCol σ v (far n) j i
  have hA : Gram σ A := fun i j =>
    shearCol_gram hi v (far n) (by rw [far_rev]; exact zero_ne_far _) (full_far _ _) hv i j
  let a : Matrix.GeneralLinearGroup (Fin (n+2)) K :=
    ⟨A, reflection σ A, mul_eq_one_comm.mp (gram_inv hA), gram_inv hA⟩
  let g : bigU σ n := ⟨a, Subgroup.subset_closure ((gram_iff σ _ form_apply _).mpr hA)⟩
  have col (i) : g.val.val i (far n) = v i := by
    change shearCol σ v (far n) (far n) i = v i
    rw [shearCol, ite_eq_left rfl]
  have off (i j : Fin (n+2)) (hi : i ≠ 0) (hj : j ≠ far n) :
      g.val.val i j = pin j i := by
    change shearCol σ v (far n) j i = _
    rw [shearCol, ite_eq_right hj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, far_rev]
    rw [show (pin 0 i : K) = 0 from ite_eq_right hi.symm,mul_zero,sub_zero]
  have hg : g ∈ unip σ n := by
    refine Subgroup.subset_closure ⟨Subgroup.subset_closure ?_,?_,?_⟩
    · intro i hi
      have h : i ≠ 0 := fun e => by subst i; exact Nat.lt_irrefl 0 hi
      exact (off _ _ h (zero_ne_far n)).trans (ite_eq_right h.symm)
    · intro i
      rcases cases3 i with rfl | rfl | ⟨j,rfl⟩
      · change shearCol σ v (far n) 0 0 = 1
        simp only [shearCol, zero_ne_far, ↓reduceIte, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, zero_rev, far_rev, v, full_far, map_one, pin_same, sub_self,
          zero_mul, sub_zero]
      · exact (col _).trans (full_far _ _)
      · exact (off _ _ (mid_ne_zero _) (mid_ne_far _)).trans (pin_same _)
    · intro i j hij
      exact (off _ _ (mid_ne_zero _) (mid_ne_far _)).trans
        (ite_eq_right (fun h => hij (mid_inj.mp h.symm)))
  exact ⟨⟨g,hg⟩,funext (fun i => (col _).trans (full_mid x z i)),(col _).trans (full_zero x z)⟩

set_option maxHeartbeats 3800000 in
theorem depth_coords (hi : Function.Involutive σ) (u : unip σ n) (a b : ℕ) :
    (∀ i j, AtDepth k (if i = 0 ∧ j = far n then b else a) (offset u i j)) ↔
    (∀ i, AtDepth k a (horizontal u i)) ∧ AtDepth k b (centerEntry u) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa [offset,Matrix.one_apply,horizontal] using h (mid n i) (far n)
    · simpa [offset,Matrix.one_apply,centerEntry] using h 0 (far n)
  rintro ⟨hx,hz⟩ i j
  by_cases h : i = j
  · subst j
    rw [offset,Matrix.sub_apply,Matrix.one_apply_eq,radical_diag,sub_self]
    exact Deep.zero _
  rw [offset,Matrix.sub_apply,Matrix.one_apply_ne h,sub_zero]
  by_cases hj : j = far n
  · subst j
    rcases cases3 i with rfl | rfl | ⟨t,rfl⟩
    · simpa only [centerEntry,and_self, ↓reduceIte] using hz
    · exact (h rfl).elim
    · rw [ite_eq_right (fun a => mid_ne_zero t a.1)]
      exact hx t
  rw [ite_eq_right (fun e => hj e.2)]
  by_cases hi0 : i = 0
  · subst i
    rcases cases3 j with rfl | rfl | ⟨t,rfl⟩
    · exact (h rfl).elim
    · exact (hj rfl).elim
    rw [top_entry hi]
    exact ((hx _).conj σ (tpow_fixed σ _)).neg
  rw [radical_off u h hi0 hj]
  exact Deep.zero _

set_option maxHeartbeats 3800000 in
theorem at_root (hi : Function.Involutive σ) (u : unip σ n) (l : ℕ) :
    u ∈ rootLevel σ n l ↔
      (∀ i, AtDepth k l (horizontal u i)) ∧ AtDepth k l (centerEntry u) := by
  rw [rootLevel_iff, ← depth_coords hi]
  simp only [ite_self, AtDepth]

set_option maxHeartbeats 3800000 in
theorem scaled_root (hi : Function.Involutive σ) {e : unip σ n ≃* unip σ n}
    (he : Dilates e) (u : unip σ n) (l : ℕ) :
    u ∈ (rootLevel σ n l).map e.toMonoidHom ↔
      (∀ i, AtDepth k (l+1) (horizontal u i)) ∧ AtDepth k (l+2) (centerEntry u) := by
  obtain ⟨v,rfl⟩ := e.surjective u
  rw [← depth_coords hi, show e v = e.toMonoidHom v from rfl, Subgroup.mem_map_iff_mem e.injective,
    rootLevel_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change AtDepth k l (offset v i j) ↔ AtDepth k _ (offset (e v) i j)
  rw [he.step, speed]
  split <;> rw [Nat.add_comm l,deep_cancel]

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable {l : ℕ} {e : unip σ n ≃* unip σ n}

/- At level two or deeper, the quadratic part has no effect on the quotient. -/
set_option maxHeartbeats 3800000 in
theorem class_error (hl : 2 ≤ l) (u v : rootLevel σ n l) (i j : Fin (n+2)) :
    AtDepth k (l+2) (offset (u.val⁻¹*v.val) i j -
      (v.val.val.val.val i j - u.val.val.val.val i j)) := by
  let A := u.val.val.val.val
  let B := v.val.val.val.val
  let T := (u.val⁻¹).val.val.val
  have he : T*A = 1 := u.val.val.val.inv_val
  have hf : T*B - 1 - (B-A) = (T-1)*(B-A) := by
    rw [sub_mul,mul_sub,he,one_mul]
  change AtDepth k _ ((T*B - 1 - (B-A)) i j)
  rw [hf, Matrix.mul_apply]
  apply deep_shrink (show l+2 ≤ l+l by omega)
  apply deep_sum
  intro a _
  have hi := (rootLevel_iff _ _).mp ((rootLevel σ n l).inv_mem u.property) i a
  have hv := (rootLevel_iff _ _).mp v.property a j
  have hu := (rootLevel_iff _ _).mp u.property a j
  refine deep_prod hi ?_
  have h := hv.sub hu
  rw [offset,offset,Matrix.sub_apply,Matrix.sub_apply,sub_sub_sub_cancel_right] at h
  exact h

set_option maxHeartbeats 3800000 in
theorem class_rule (hi : Function.Involutive σ) (he : Dilates e)
    (hl : 2 ≤ l) (u v : rootLevel σ n l) :
    (u : rootLevel σ n l ⧸ ((rootLevel σ n l).map e.toMonoidHom).subgroupOf
      (rootLevel σ n l)) = v ↔
    (∀ i, AtDepth k (l+1) (horizontal v.val i - horizontal u.val i)) ∧
    AtDepth k (l+2) (centerEntry v.val - centerEntry u.val) := by
  rw [QuotientGroup.eq]
  change u.val⁻¹*v.val ∈ (rootLevel σ n l).map e.toMonoidHom ↔ _
  rw [scaled_root hi he]
  have ce (i : Fin (n+2)) (h : i ≠ far n) (m : ℕ) (hm : m ≤ l+2) :
      AtDepth k m ((u.val⁻¹*v.val).val.val.val i (far n)) ↔
      AtDepth k m (v.val.val.val.val i (far n) - u.val.val.val.val i (far n)) := by
    have d := deep_shrink hm (class_error hl u v i (far n))
    rw [offset,Matrix.sub_apply,Matrix.one_apply_ne h,sub_zero] at d
    constructor
    · intro h
      simpa only [sub_sub_cancel] using h.sub d
    · intro h
      simpa only [sub_add_cancel] using d.add h
  exact and_congr (forall_congr' fun i => ce _ (mid_ne_far i) _ (by omega))
    (ce _ (zero_ne_far n) _ le_rfl)

set_option maxHeartbeats 3800000 in
def correction (σ : K ≃ₐ[LaurentSeries k] K) (x : Fin n → K) :=
  pairing σ x x * 2⁻¹

set_option maxHeartbeats 3800000 in
theorem correction_fixed (hi : Function.Involutive σ) (x : Fin n → K) :
    σ (correction σ x) = correction σ x := by
  rw [correction, map_mul, map_inv₀, map_ofNat, pairing, map_sum]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  simp only [Fin.revPerm_apply,Fin.rev_rev,map_mul,hi (x i), mul_comm]

variable [Fintype k]

set_option maxHeartbeats 3800000 in
theorem twice_correction (ho : Fintype.card k % 2 = 1) (σ : K ≃ₐ[LaurentSeries k] K)
    (x : Fin n → K) : correction σ x + correction σ x = pairing σ x x := by
  have h := (odd_two (K := K) ho).1
  unfold correction
  field_simp
  ring

set_option maxHeartbeats 3800000 in
theorem correction_depth (ho : Fintype.card k % 2 = 1) (σ : K ≃ₐ[LaurentSeries k] K)
    {x : Fin n → K} (hl : 2 ≤ l) (hx : ∀ i, AtDepth k l (x i)) :
    AtDepth k (l+2) (correction σ x) := by
  have hd : AtDepth k (l+l) (pairing σ x x) :=
    deep_sum _ _ (fun i _ => deep_prod ((hx i).conj σ (tpow_fixed σ _)) (hx i.rev))
  exact deep_shrink (by omega) (hd.mul (odd_two (K := K) ho).2)

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

set_option maxHeartbeats 3800000 in
theorem dilation_index (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) {l : ℕ} (hl : 2 ≤ l)
    {e : unip σ n ≃* unip σ n} (he : Dilates e) :
    ((rootLevel σ n l).map e.toMonoidHom).relIndex (rootLevel σ n l) =
      Fintype.card k ^ (2*(n+1)) := by
  have hi := aut_involutive hdeg σ
  obtain ⟨b, hb, _, hs, hpr⟩ := primitive_trace hdeg σ hσ
  let I := (Fin n → k × k) × (k × k)
  let X := fun (p : I) (i : Fin n) => tpow k K l * horizontalRep b (p.1 i)
  let Y := fun p : I => tpow k K l * centralRep b p.2
  let Z := fun p : I => Y p - correction σ (X p)
  have hx (p : I) (i) : AtDepth k l (X p i) := (Deep.self _).mul (horizontal_int hb _)
  have hy (p : I) : AtDepth k l (Y p) := (Deep.self _).mul (central_int hb _)
  have hc (p : I) := correction_depth ho σ hl (hx p)
  have hz (p : I) : AtDepth k l (Z p) := (hy p).sub (deep_shrink (by omega) (hc p))
  have hrep (p : I) : ∃ u : rootLevel σ n l, horizontal u.val = X p ∧ centerEntry u.val = Z p := by
    have ht : σ (Z p) + pairing σ (X p) (X p) + Z p = 0 := by
      have ht' : σ (Y p) = -Y p := by
        unfold Y
        rw [map_mul, tpow_fixed, central_trace σ hs, mul_neg]
      unfold Z
      rw [map_sub, ht', correction_fixed hi, ← twice_correction ho]
      ring
    obtain ⟨u,hux,huz⟩ := make_root hi (X p) (Z p) ht
    have hd := (at_root hi u l).mpr (by rw [hux,huz]; exact ⟨hx p,hz p⟩)
    exact ⟨⟨u,hd⟩,hux,huz⟩
  choose u hu using hrep
  have hcard : Nat.card I = Fintype.card k ^ (2*(n+1)) := by
    simp only [I, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [pow_mul, pow_succ, sq]
  rw [← hcard]
  refine quotient_count u ?_ ?_
  · intro p q h
    have eh := (class_rule hi he hl (u p) (u q)).mp h
    rw [(hu p).1, (hu q).1, (hu p).2, (hu q).2] at eh
    apply Prod.ext
    · funext i
      have hh := eh.1 i
      unfold X at hh
      rw [← mul_sub,deep_cancel] at hh
      exact (horizontal_unique ho hdeg σ hσ hpr hs hh).symm
    · have hh : AtDepth k (l+2) (Y q - Y p) := by
        convert eh.2.add ((hc q).sub (hc p)) using 1
        unfold Z
        ring
      unfold Y at hh
      rw [← mul_sub,deep_cancel] at hh
      exact (central_unique hb hpr hh).symm
  · intro v
    obtain ⟨hvx,hvz⟩ := (at_root hi _ _).mp v.property
    have hvc := correction_depth ho σ hl hvx
    have hd : AtDepth k l (centerEntry v.val + correction σ (horizontal v.val)) :=
      hvz.add (deep_shrink (by omega) hvc)
    have ht : σ (centerEntry v.val + correction σ (horizontal v.val)) =
        -(centerEntry v.val + correction σ (horizontal v.val)) := by
      rw [map_add, correction_fixed hi]
      linear_combination root_pair v.val + twice_correction ho σ (horizontal v.val)
    obtain ⟨c,hc⟩ := scaled_central_cover hdeg hσ hb hpr hs hd ht
    have hh (i : Fin n) : ∃ a : k × k, AtDepth k (l+1)
        (horizontal v.val i - tpow k K l * horizontalRep b a) := by
      obtain ⟨y,hy,hy'⟩ := hvx i
      obtain ⟨a,ha⟩ := horizontal_cover ho hdeg σ hσ hb hpr hs hy
      exact ⟨a, by rw [hy', ← mul_sub]; exact deep_cancel.mpr ha⟩
    choose a ha using hh
    let p : I := (a,c)
    refine ⟨p, (class_rule hi he hl (u p) v).mpr ?_⟩
    rw [(hu p).1,(hu p).2]
    refine ⟨ha, ?_⟩
    have ha' : AtDepth k (l+2) (centerEntry v.val + correction σ (horizontal v.val) - Y p) := hc
    have hcp := correction_depth ho σ hl (hx p)
    convert (ha'.sub hvc).add hcp using 1
    unfold Z
    ring

end UnitaryV4

namespace HigherRank
variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)}
    {q d : ℕ} {a : ℂ} {F : ℂ → ι → V} {p : ι → ι} {o : ι}

/- A simple finite-fiber symmetry criterion for the vector-valued truncations. -/
set_option maxHeartbeats 3800000 in
theorem fixed_symmetry (E : ι ≃ ι × Fin d) (he : ∀ i, (E i).1 = p i)
    (ho : p o = o) (hp : ∀ i, ∃ j : ℕ, p^[j] i = o)
    (L : Subgroup G) (hl : H L)
    (hs : ∀ h ∈ L, ∃ e : ι ≃ ι, e o = o ∧ (∀ i, e (p i) = p (e i)) ∧
      ∀ s i, τ h (F s i) = F s (e i)) :
    FixedCuts H τ (defect q d a p F) := by
  classical
  let A := fun j : ℕ => {i | p^[j] i = o}
  have finite (j : ℕ) : (A j).Finite := by
    induction j with
    | zero =>
      change {i | i = o}.Finite
      exact Set.finite_singleton _
    | succ j ih =>
      have hh := (ih.prod (Set.finite_univ (α := Fin d))).image E.symm
      apply hh.subset
      intro i hi
      refine ⟨E i, ⟨?_,Set.mem_univ _⟩, E.symm_apply_apply _⟩
      change p^[j] (E i).1 = o
      rw [he,← Function.iterate_succ_apply]
      exact hi
  refine ⟨L,hl,fun b => ?_⟩
  choose r hr using hp
  let m := b.sup r
  refine ⟨(finite m).toFinset,?_,?_⟩
  · intro i hi
    rw [Set.Finite.mem_toFinset]
    change p^[m] i = o
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show r i ≤ m from Finset.le_sup hi)
    rw [hb, Nat.add_comm, Function.iterate_add_apply, hr]
    exact Function.iterate_fixed ho b
  · intro s h hh
    obtain ⟨e,eo,ep,ef⟩ := hs h hh
    rw [map_sum]
    apply Finset.sum_equiv e
    · intro i
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      change p^[m] i = o ↔ p^[m] (e i) = o
      have ce : Function.Semiconj e p p := ep
      have hc : e (p^[m] i) = p^[m] (e i) := ce.iterate_right m i
      have hx : e (p^[m] i) = e o ↔ p^[m] i = o := e.injective.eq_iff
      rw [hc,eo] at hx
      exact hx.symm
    · intro i _
      rw [defect,defect,map_sub,map_smul,ef,ef,ep]

/- Compact support of a smooth coefficient only controls finitely many Levi
cosets at a time. It suffices to prove the recursion on these cosets. -/
set_option maxHeartbeats 3800000 in
theorem escape_of_recursion {C : Subgroup G} (v : ι → V) (r : ι → G)
    (hv : (Set.range v).Finite)
    (samples : ∀ s i, ∃ z : ℂ, F s i = z • τ (r i) (v i))
    (step : ∀ S : Set (G ⧸ C), S.Finite → ∃ t : Finset ι, ∀ s i, i ∉ t →
      ((r i : G ⧸ C) ∈ S ∨ (r (p i) : G ⧸ C) ∈ S) →
      F s i = (a * parameter q s ^ 4 / d) • F s (p i)) :
    Escapes C τ (defect q d a p F) := by
  refine ⟨Set.range v,hv,fun S hS => ?_⟩
  obtain ⟨t,ht⟩ := step S hS
  refine ⟨t,fun s i hi => ?_⟩
  let W := Submodule.span ℂ {w | ∃ v' ∈ Set.range v, ∃ h : G, (h : G ⧸ C) ∉ S ∧ w = τ h v'}
  have hm (j : ι) (hj : (r j : G ⧸ C) ∉ S) : F s j ∈ W := by
    obtain ⟨z,hz⟩ := samples s j
    rw [hz]
    exact W.smul_mem z (Submodule.subset_span ⟨v j,⟨j,rfl⟩,r j,hj,rfl⟩)
  by_cases h : (r i : G ⧸ C) ∈ S ∨ (r (p i) : G ⧸ C) ∈ S
  · rw [defect, ht s i hi h, sub_self]
    exact W.zero_mem
  · exact W.sub_mem (hm i (fun h' => h (.inl h')))
      (W.smul_mem _ (hm (p i) (fun h' => h (.inr h'))))

end HigherRank


namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
def Flip (w : bigU σ n) : Prop := ∀ i j, w.val.val i j =
  if (i.val = 0 ∧ j.val = n+1) ∨ (i.val = n+1 ∧ j.val = 0) ∨
    (0 < i.val ∧ i.val < n+1 ∧ i = j) then 1 else 0

variable {w p y : bigU σ n} {u : unip σ n}

set_option maxHeartbeats 3800000 in
theorem Flip.last (hw : Flip w) (j : Fin (n+2)) :
    w.val.val (far n) j = pin 0 j := by
  rw [hw,pin]
  refine if_congr ?_ rfl rfl
  have e : (far n).val = n+1 := rfl
  constructor
  · rintro (h | h | h)
    · have := h.1; omega
    · exact Fin.ext h.2.symm
    · have := h.2.1; omega
  · rintro rfl
    exact .inr (.inl ⟨rfl,rfl⟩)

set_option maxHeartbeats 3800000 in
theorem Flip.middle (hw : Flip w) (i : Fin n) (j : Fin (n+2)) :
    w.val.val (mid n i) j = pin (mid n i) j := by
  rw [hw,pin]
  have e : (mid n i).val = i.val + 1 := rfl
  refine if_congr ?_ rfl rfl
  rw [e]
  omega

set_option maxHeartbeats 3800000 in
theorem radical_mid (u : unip σ n) (i j : Fin n) :
    u.val.val.val (mid n i) (mid n j) = pin i j := by
  change innerBlock u.val.val.val i j = _
  rw [(radical_shape u.property).2.2,Matrix.one_apply]
  rfl

set_option maxHeartbeats 3800000 in
theorem compact_row (hw : Flip w) (hp : p ∈ parabolic σ n)
    (he : w * u.val = p * y) (j : Fin (n+2)) :
    y.val.val (far n) j = σ (p.val.val 0 0) * u.val.val.val 0 j := by
  have h := congrArg (fun g : bigU σ n => g.val.val (far n) j) he
  change (w.val.val * u.val.val.val) (far n) j = (p.val.val * y.val.val) (far n) j at h
  have ha : (w.val.val * u.val.val.val) (far n) j = u.val.val.val 0 j := by
    simp [Matrix.mul_apply, hw.last, pin]
  rw [ha, Matrix.mul_apply, Finset.sum_eq_single (far n)] at h
  · rw [h,← mul_assoc,corners hp,one_mul]
  · intro i _ hi
    rw [last_off hp hi,zero_mul]
  · simp

set_option maxHeartbeats 3800000 in
theorem bounded_row (hw : Flip w) (hp : p ∈ parabolic σ n)
    (he : w * u.val = p * y) (hy : y ∈ bigK σ n)
    {c : K} (hc : ∀ i j, c * p.val.val (mid n i) (mid n j) ∈ ints k K)
    (i : Fin n) (j : Fin (n+2)) :
    c * (u.val.val.val (mid n i) j - p.val.val (mid n i) (far n) * y.val.val (far n) j)
      ∈ ints k K := by
  have h := congrArg (fun g : bigU σ n => g.val.val (mid n i) j) he
  change (w.val.val * u.val.val.val) (mid n i) j = (p.val.val * y.val.val) (mid n i) j at h
  have ha : (w.val.val * u.val.val.val) (mid n i) j = u.val.val.val (mid n i) j := by
    simp [Matrix.mul_apply, hw.middle, pin]
  rw [ha, Matrix.mul_apply, sum3, parabolic_col hp _ (Nat.succ_pos _), zero_mul, zero_add] at h
  rw [h, add_sub_cancel_right, Finset.mul_sum]
  apply (ints k K).sum_mem
  intro a _
  rw [← mul_assoc]
  exact (ints k K).mul_mem (hc _ _) (integral_entries hy _ _)

set_option maxHeartbeats 3800000 in
theorem minor_bound (hi : Function.Involutive σ) (hw : Flip w) (hp : p ∈ parabolic σ n)
    (he : w * u.val = p * y) (hy : y ∈ bigK σ n)
    {c : K} (hc : ∀ i j, c * p.val.val (mid n i) (mid n j) ∈ ints k K)
    (hc0 : c ∈ ints k K) (i : Fin n) :
    c * σ (p.val.val 0 0) * σ (horizontal u i) * horizontal u i ∈ ints k K := by
  let j := mid n i.rev
  let R := ints k K
  have B := bounded_row hw hp he hy hc i
  have hδ : (pin i i.rev : K) ∈ R := by unfold pin; split <;> simp
  have h := R.sub_mem (R.sub_mem
    (R.mul_mem (B j) (integral_entries hy (far n) (far n)))
    (R.mul_mem (B (far n)) (integral_entries hy (far n) j)))
    (R.mul_mem (R.mul_mem hc0 hδ) (integral_entries hy (far n) (far n)))
  unfold j at h
  rw [radical_mid,compact_row hw hp he (mid n i.rev),top_entry hi,Fin.rev_rev] at h
  convert h using 1
  unfold horizontal
  ring

end UnitaryV4

namespace UnitaryV4
section Nonunits
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
set_option maxHeartbeats 3800000 in
theorem Deep.nonsmall {r x : K} (h : Deep k r x) (hr : r⁻¹ ∉ ints k K)
    (hx : x ≠ 0) : x⁻¹ ∉ ints k K := by
  obtain ⟨y, hy, rfl⟩ := h
  intro hxy
  have h' := (ints k K).mul_mem hxy hy
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul hx), mul_one] at h'
  exact hr h'

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

/- A unit plus an element of a proper principal ideal is again a unit. -/
set_option maxHeartbeats 3800000 in
theorem perturb_unit (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl)
    {r x a : K} (hr : r⁻¹ ∉ ints k K) (hx : Deep k r x)
    (ha : a ≠ 0) (hi : a⁻¹ ∈ ints k K) :
    a + x ≠ 0 ∧ (a + x)⁻¹ ∈ ints k K := by
  by_cases hx0 : x = 0
  · simpa [hx0] using And.intro ha hi
  have hh := hx.nonsmall hr hx0
  have hu : (a + x) / x ∉ ints k K := by
    intro h
    apply hh
    have h' := (ints k K).mul_mem hi ((ints k K).sub_mem h (Subring.one_mem _))
    rw [add_div, div_self hx0, add_sub_cancel_right, ← mul_div_assoc,
      inv_mul_cancel₀ ha, one_div] at h'
    exact h'
  have hne : a + x ≠ 0 := by
    intro he
    apply hu
    rw [he, zero_div]
    exact Subring.zero_mem _
  have h' := (integral_or_inv hdeg σ hσ ((a+x)/x)).resolve_left hu
  rw [inv_div] at h'
  refine ⟨hne, ?_⟩
  have he : (a+x)⁻¹ = a⁻¹ * (1 - x / (a+x)) := by field_simp; ring
  rw [he]
  exact (ints k K).mul_mem hi ((ints k K).sub_mem (Subring.one_mem _) h')


end Nonunits
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
variable (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
include hdeg hσ

set_option maxHeartbeats 3800000 in
theorem small_from_minor {s x : K} {l C : ℕ}
    (hs : AtDepth k (l+l+C) s)
    (hb : tpow k K C * s * σ x * x ∈ ints k K) :
    AtDepth k l (s*x) := by
  have ht := tpow_ne k K l
  refine ⟨(s*x)/tpow k K l, integral_of_prod hdeg σ hσ _ ?_, (mul_div_cancel₀ _ ht).symm⟩
  obtain ⟨b,hb',h⟩ := hs.conj σ (tpow_fixed σ _)
  rw [tpow_add,tpow_add] at h
  rw [map_div₀,map_mul,tpow_fixed,h]
  convert (ints k K).mul_mem hb' hb using 1
  field_simp

set_option maxHeartbeats 3800000 in
theorem conjugate_ratio (z : K) : z / σ z ∈ ints k K := by
  rcases integral_or_inv hdeg σ hσ (z / σ z) with h | h
  · exact h
  have h' := conjugate_integral σ h
  rwa [inv_div,map_div₀,aut_involutive hdeg σ z] at h'

set_option maxHeartbeats 3800000 in
theorem last_row_unit {y : bigU σ n} (hy : y ∈ bigK σ n)
    (hsmall : ∀ j, j ≠ far n → AtDepth k 1 (y.val.val (far n) j)) :
    y.val.val (far n) (far n) ≠ 0 ∧ (y.val.val (far n) (far n))⁻¹ ∈ ints k K := by
  let f := fun j => y.val.val (far n) j * (y⁻¹).val.val j (far n)
  have he : ∑ j, f j = 1 := by
    have hh : y.val.val * (y⁻¹).val.val = 1 := y.val.val_inv
    exact (show ∑ j, f j = (y.val.val * (y⁻¹).val.val) (far n) (far n)
      by rw [Matrix.mul_apply]).trans (by rw [hh,Matrix.one_apply_eq])
  have hi := integral_entries ((bigK σ n).inv_mem hy)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (far n))] at he
  have hd : AtDepth k 1 (∑ j ∈ Finset.univ.erase (far n), f j) :=
    deep_sum _ _ fun j hj => (hsmall j (Finset.mem_erase.mp hj).1).mul (hi _ _)
  have ht : (tpow k K 1)⁻¹ ∉ ints k K := fun hh =>
    tpow_proper hdeg σ hσ ⟨_,hh,(mul_inv_cancel₀ (tpow_ne k K 1)).symm⟩
  have hx := perturb_unit hdeg σ hσ ht hd.neg (one_ne_zero : (1:K) ≠ 0)
    (by rw [inv_one];exact Subring.one_mem _)
  rw [← sub_eq_add_neg, ← eq_sub_of_add_eq he] at hx
  change y.val.val (far n) (far n) * (y⁻¹).val.val (far n) (far n) ≠ 0 ∧
      (y.val.val (far n) (far n) * (y⁻¹).val.val (far n) (far n))⁻¹ ∈ ints k K at hx
  have h := (ints k K).mul_mem hx.2 (hi (far n) (far n))
  rw [mul_inv,mul_assoc,inv_mul_cancel₀ (right_ne_zero_of_mul hx.1),mul_one] at h
  exact ⟨left_ne_zero_of_mul hx.1,h⟩

set_option maxHeartbeats 3800000 in
def GoodChart (l : ℕ) (u : unip σ n) : Prop :=
  centerEntry u ≠ 0 ∧ AtDepth k l (centerEntry u)⁻¹ ∧
    ∀ i, AtDepth k l (horizontal u i / σ (centerEntry u))

set_option maxHeartbeats 3800000 in
theorem chart_of_depth {w p y : bigU σ n} {u : unip σ n} {C l : ℕ} (hl : 1 ≤ l)
    (hw : Flip w) (hp : p ∈ parabolic σ n) (he : w * u.val = p * y)
    (hy : y ∈ bigK σ n)
    (hc : ∀ i j, tpow k K C * p.val.val (mid n i) (mid n j) ∈ ints k K)
    (hs : AtDepth k (l+l+C) (σ (p.val.val 0 0))) : GoodChart l u := by
  let s := σ (p.val.val 0 0)
  have hi := aut_involutive hdeg σ
  have hx (i : Fin n) : AtDepth k l (s * horizontal u i) :=
    small_from_minor hdeg hσ hs (minor_bound hi hw hp he hy hc (tpow_mem _ _ _) i)
  have hsmall (j : Fin (n+2)) (hj : j ≠ far n) : AtDepth k 1 (y.val.val (far n) j) := by
    rw [compact_row hw hp he]
    rcases cases3 j with rfl | rfl | ⟨i,rfl⟩
    · rw [radical_diag,mul_one]
      exact deep_shrink (by omega) hs
    · exact (hj rfl).elim
    rw [top_entry hi,mul_neg]
    have h := ((hx i.rev).conj σ (tpow_fixed σ l)).mul' (conjugate_ratio hdeg hσ s)
    have hs0 : σ s ≠ 0 :=
      σ.map_ne_zero_iff.mpr (left_ne_zero_of_mul ((corners hp).trans_ne one_ne_zero))
    rw [map_mul,← mul_assoc,div_mul_cancel₀ _ hs0] at h
    exact (deep_shrink hl h).neg
  have hz := last_row_unit hdeg hσ hy hsmall
  rw [compact_row hw hp he] at hz
  change s * centerEntry u ≠ 0 ∧ (s * centerEntry u)⁻¹ ∈ ints k K at hz
  have hs0 := left_ne_zero_of_mul hz.1
  refine ⟨right_ne_zero_of_mul hz.1, ?_, fun i => ?_⟩
  · have h := (deep_shrink (show l ≤ l+l+C by omega) hs).mul hz.2
    change AtDepth k l (s * (s*centerEntry u)⁻¹) at h
    rwa [mul_inv,← mul_assoc,mul_inv_cancel₀ hs0,one_mul] at h
  · have h := ((hx i).mul hz.2).mul (conjugate_ratio hdeg hσ (centerEntry u))
    convert h using 1
    have h0 := right_ne_zero_of_mul hz.1
    have hn := σ.map_ne_zero_iff.mpr h0
    field_simp

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable {w : bigU σ n} {l : ℕ}

set_option maxHeartbeats 3800000 in
theorem inverse_entry (g : bigU σ n) (i j : Fin (n+2)) :
    (g⁻¹).val.val i j = σ (g.val.val j.rev i.rev) := by
  have h := gram_inv (gram_big g)
  have he : reflection σ g.val.val = (g⁻¹).val.val := by
    calc
      _ = reflection σ g.val.val * (g.val.val * (g⁻¹).val.val) := by
        rw [show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv, mul_one]
      _ = _ := by rw [← mul_assoc,h, one_mul]
  rw [← he]
  rfl

set_option maxHeartbeats 3800000 in
theorem Flip.inverse_first (hw : Flip w) (u : unip σ n) (i : Fin (n+2)) :
    ((w * u.val)⁻¹).val.val i 0 = σ (u.val.val.val 0 i.rev) := by
  rw [inverse_entry,zero_rev]
  change σ ((w.val.val * u.val.val.val) (far n) i.rev) = _
  simp [Matrix.mul_apply, hw.last, pin]

set_option maxHeartbeats 3800000 in
theorem near_shear (v : Fin (n+2) → K) (hv : v 0 = 1)
    (hd : ∀ i, i ≠ 0 → AtDepth k l (v i)) (σ : K ≃ₐ[LaurentSeries k] K)
    (i j : Fin (n+2)) :
    AtDepth k l (shearCol σ v 0 j i - (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i j) := by
  rw [Matrix.one_apply]
  by_cases hj : j = 0
  · subst j
    rw [shearCol,ite_eq_left rfl]
    by_cases hi : i = 0
    · subst i; rw [ite_eq_left rfl,hv,sub_self]; exact Deep.zero _
    rw [ite_eq_right hi,sub_zero]; exact hd _ hi
  rw [shearCol,ite_eq_right hj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_rev,
    pin_swap j i]
  change AtDepth k l (pin i j - _ - pin i j)
  rw [sub_right_comm,sub_self,zero_sub]
  apply Deep.neg
  apply Deep.mul
  · by_cases h : j = far n
    · subst j
      rw [far_rev,hv,map_one,pin_same,sub_self]; exact Deep.zero _
    rw [show (pin (far n) j : K) = 0 from ite_eq_right (Ne.symm h), sub_zero]
    have he : j.rev ≠ 0 := by rw [Fin.rev_ne_iff,zero_rev]; exact h
    exact (hd _ he).conj σ (tpow_fixed _ _)
  · unfold pin; split <;> simp

set_option maxHeartbeats 3800000 in
theorem normalize_chart (hi : Function.Involutive σ) (g : bigU σ n) {a : K}
    (ha : a ≠ 0) (h0 : (g⁻¹).val.val 0 0 = a)
    (hsmall : ∀ i, i ≠ 0 → AtDepth k l ((g⁻¹).val.val i 0 / a)) :
    ∃ t ∈ congruence σ n (tpow k K l), g * t ∈ parabolic σ n ∧
      (g * t).val.val 0 0 = a⁻¹ ∧
      ∀ i j : Fin n, (g*t).val.val (mid n i) (mid n j) =
        g.val.val (mid n i) (mid n j) -
          σ ((g⁻¹).val.val (mid n j.rev) 0 / a) * g.val.val (mid n i) (far n) := by
  let v := fun i => (g⁻¹).val.val i 0 / a
  have hzero : v 0 = 1 := by simp only [v,h0,div_self ha]
  have hz : pairing σ v v = 0 := by
    have h := gram_big g⁻¹ 0 0
    rw [zero_rev,pin,ite_eq_right (far_ne_zero n)] at h
    simp only [pairing,v,map_div₀, div_mul_div_comm, ← Finset.sum_div]
    unfold pairing at h
    rw [h,zero_div]
  have hb (i) : v i ∈ ints k K := by
    by_cases he : i = 0
    · rw [he,hzero]; exact Subring.one_mem _
    exact (hsmall i he).mem (tpow_mem _ _ _)
  let A := Matrix.of fun i j : Fin (n+2) => shearCol σ v 0 j i
  have hg : Gram σ A := fun i j =>
    shearCol_gram hi v 0 (by rw [zero_rev]; exact far_ne_zero n) hzero hz i j
  obtain ⟨t,ht,he⟩ := compact_of_gram hg (fun i j => shearCol_int σ v hb _ _ _)
  have col (i) : (g*t).val.val i 0 =
      (1 : Matrix (Fin (n+2)) (Fin (n+2)) K) i 0 / a := by
    change (g.val.val * t.val.val) i 0 = _
    have hk : g.val.val * (g⁻¹).val.val = 1 := g.val.val_inv
    rw [he, Matrix.mul_apply]
    simp only [A, Matrix.of_apply,shearCol,↓reduceIte,v,← mul_div_assoc,← Finset.sum_div]
    rw [← Matrix.mul_apply,hk]
  refine ⟨t, ⟨ht,?_⟩,Subgroup.subset_closure ?_,?_,?_⟩
  · intro i j
    rw [he,Matrix.sub_apply]
    exact near_shear v hzero hsmall σ i j
  · intro i h
    rw [col, Matrix.one_apply_ne (fun e => by subst i;exact Nat.lt_irrefl _ h),zero_div]
  · rw [col,Matrix.one_apply_eq,one_div]
  · intro i j
    change (g.val.val * t.val.val) (mid n i) (mid n j) = _
    rw [he,Matrix.mul_apply]
    simp only [A,Matrix.of_apply,shearCol,mid_ne_zero,↓reduceIte,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,zero_rev,mid_rev,show (pin (far n) (mid n j) : K) = 0
        from ite_eq_right (far_ne_mid _),sub_zero,mul_sub, Finset.sum_sub_distrib]
    simp [v,pin]
    ring

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable {w : bigU σ n} {u : unip σ n} {l : ℕ}

set_option maxHeartbeats 3800000 in
theorem Flip.mid_mul (hw : Flip w) (u : unip σ n) (i : Fin n) (j : Fin (n+2)) :
    (w * u.val).val.val (mid n i) j = u.val.val.val (mid n i) j := by
  change (w.val.val * u.val.val.val) _ _ = _
  simp [Matrix.mul_apply,hw.middle,pin]

set_option maxHeartbeats 3800000 in
theorem Flip.rev_mid (hi : Function.Involutive σ) (hw : Flip w)
    (u : unip σ n) (i : Fin n) :
    ((w * u.val)⁻¹).val.val (mid n i) 0 = -horizontal u i := by
  rw [hw.inverse_first,mid_rev,top_entry hi, Fin.rev_rev,map_neg,hi _]

set_option maxHeartbeats 3800000 in
theorem lower_chart (hi : Function.Involutive σ) (hw : Flip w)
    (hu : GoodChart l u) :
    ∃ t ∈ congruence σ n (tpow k K l), w * u.val * t ∈ parabolic σ n ∧
      (w * u.val * t).val.val 0 0 = (σ (centerEntry u))⁻¹ ∧
      ∀ i j : Fin n, (w*u.val*t).val.val (mid n i) (mid n j) =
        pin i j + σ (horizontal u j.rev) / centerEntry u * horizontal u i := by
  have h0 : ((w * u.val)⁻¹).val.val 0 0 = σ (centerEntry u) := by
    rw [hw.inverse_first,zero_rev]
    rfl
  have hs (i) (hi0 : i ≠ 0) :
      AtDepth k l (((w * u.val)⁻¹).val.val i 0 / σ (centerEntry u)) := by
    rcases cases3 i with rfl | rfl | ⟨i,rfl⟩
    · exact (hi0 rfl).elim
    · rw [hw.inverse_first,far_rev,radical_diag,map_one,one_div,← map_inv₀]
      exact hu.2.1.conj σ (tpow_fixed _ _)
    · rw [hw.rev_mid hi,neg_div]
      exact (hu.2.2 i).neg
  obtain ⟨t,ht,hp,ha,hb⟩ := normalize_chart hi (w*u.val) (a := σ (centerEntry u)) (σ.map_ne_zero_iff.mpr hu.1) h0 hs
  refine ⟨t,ht,hp,ha,fun i j => ?_⟩
  rw [hb,hw.rev_mid hi,hw.mid_mul,hw.mid_mul,radical_mid,map_div₀,hi (centerEntry u),map_neg,
    neg_div,neg_mul,sub_neg_eq_add]
  rfl

set_option maxHeartbeats 3800000 in
theorem Dilates.xz {e : unip σ n ≃* unip σ n} (he : Dilates e) (u : unip σ n) :
    (∀ i, horizontal (e u) i = tpow k K 1 * horizontal u i) ∧
    centerEntry (e u) = tpow k K 2 * centerEntry u := by
  constructor
  · intro i
    have h := he.step u (mid n i) (far n)
    simpa only [horizontal,offset,Matrix.sub_apply, Matrix.one_apply_ne (mid_ne_far i),
      sub_zero,speed,mid_ne_far,mid_ne_zero,false_and,↓reduceIte] using h
  · simpa only [offset,centerEntry, Matrix.sub_apply, Matrix.one_apply_ne (zero_ne_far n),
      sub_zero,speed,and_self,↓reduceIte] using he.step u 0 (far n)

set_option maxHeartbeats 3800000 in
theorem GoodChart.twice {e : unip σ n ≃* unip σ n} (he : Dilates e)
    (h : GoodChart (l+2) u ∨ GoodChart (l+2) (e u)) :
    GoodChart l u ∧ GoodChart l (e u) := by
  have hx := (he.xz u).1
  have hz := (he.xz u).2
  have ht := tpow_ne k K 1
  have ht' := tpow_ne k K 2
  have hinv : (centerEntry u)⁻¹ = tpow k K 2 * (centerEntry (e u))⁻¹ := by
    rw [hz,mul_inv,← mul_assoc,mul_inv_cancel₀ ht', one_mul]
  have hdiv (i) : horizontal u i / σ (centerEntry u) =
      tpow k K 1 * (horizontal (e u) i / σ (centerEntry (e u))) := by
    rw [hx,hz,map_mul,tpow_fixed, show tpow k K 2 = _ from tpow_add k K 1 1,
      ← mul_div_assoc,← mul_assoc,mul_div_mul_left _ _ (mul_ne_zero ht ht)]
  have weaken (v : unip σ n) (h : GoodChart (l+2) v) : GoodChart l v :=
    ⟨h.1,deep_shrink (by omega) h.2.1,fun i => deep_shrink (by omega) (h.2.2 i)⟩
  rcases h with hu | hu
  · refine ⟨weaken _ hu,hz.trans_ne (mul_ne_zero ht' hu.1),?_,fun i => ?_⟩
    · apply (deep_cancel (l := 2)).mp
      rw [← hinv, add_comm]
      exact hu.2.1
    · apply (deep_cancel (l := 1)).mp
      rw [← hdiv]
      exact deep_shrink (by omega) (hu.2.2 i)
  · have hu' := weaken _ hu
    obtain ⟨hc,ha,hb⟩ := hu'
    refine ⟨⟨right_ne_zero_of_mul (hz.symm.trans_ne hc),?_,fun i => ?_⟩,weaken _ hu⟩
    · rw [hinv]; exact ha.mul' (tpow_mem _ _ _)
    · rw [hdiv]; exact (hb i).mul' (tpow_mem _ _ _)

end UnitaryV4

namespace UnitaryV4
open HigherRank (parameter parameter_zpow)
section Scale

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K]

set_option maxHeartbeats 3800000 in
noncomputable def squareT (k K : Type) [Field k] [Field K] [Algebra (LaurentSeries k) K] : Kˣ :=
  Units.mk0 (tpow k K 2) (tpow_ne k K 2)

set_option maxHeartbeats 3800000 in
theorem absK_pos (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    (a : Kˣ) : 0 < absK k a := by
  unfold absK
  positivity

set_option maxHeartbeats 3800000 in
theorem absK_mul (k : Type) [Field k] [Fintype k] {K : Type} [Field K]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    (a b : Kˣ) : absK k (a*b) = absK k a * absK k b := by
  have ha : (Algebra.norm (LaurentSeries k) (a : K)).orderTop ≠ ⊤ :=
    HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  have hb : (Algebra.norm (LaurentSeries k) (b : K)).orderTop ≠ ⊤ :=
    HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr b.ne_zero)
  have hq : (Fintype.card k : ℝ) ≠ 0 := by positivity
  unfold absK
  have hj : (Algebra.norm (LaurentSeries k) ((a*b : Kˣ) : K)).orderTop =
      ((Algebra.norm (LaurentSeries k) (a : K)).orderTop.untop ha : ℤ) +
      (↑((Algebra.norm (LaurentSeries k) (b : K)).orderTop.untop hb) : WithTop ℤ) := by
    rw [Units.val_mul, map_mul, HahnSeries.orderTop_mul, WithTop.coe_untop, WithTop.coe_untop]
  have hu : ∀ (x : WithTop ℤ) (h : x ≠ ⊤) (i j : ℤ), x = ↑i + ↑j → x.untop h = i+j := by
    intro x h i j he
    rw [← WithTop.coe_add] at he
    subst x
    rfl
  rw [hu _ _ _ _ hj, neg_add, zpow_add₀ hq]

set_option maxHeartbeats 3800000 in
theorem absK_square (hdeg : Module.finrank (LaurentSeries k) K = 2) :
    absK k (squareT k K) = (Fintype.card k : ℝ)^(-(4 : ℤ)) := by
  have h : (Algebra.norm (LaurentSeries k) (squareT k K : K)).orderTop = ↑(4 : ℤ) := by
    change (Algebra.norm (LaurentSeries k) (algebraMap (LaurentSeries k) K
      (HahnSeries.single ((2 : ℕ) : ℤ) (1 : k)))).orderTop = _
    rw [Algebra.norm_algebraMap, hdeg, HahnSeries.single_pow, one_pow,
      HahnSeries.orderTop_single one_ne_zero]
    norm_num
  have he : ∀ (x : WithTop ℤ) (hx : x ≠ ⊤), x = ↑(4 : ℤ) → x.untop hx = 4 := by
    intro x hx h'
    subst x
    rfl
  unfold absK
  rw [he _ _ h]

set_option maxHeartbeats 3800000 in
theorem modulus_square (hdeg : Module.finrank (LaurentSeries k) K = 2) (n : ℕ) (s : ℂ) :
    (absK k (squareT k K) : ℂ) ^ (s + ((↑(n+1 : ℕ) : ℂ)/2)) =
    parameter (Fintype.card k) s ^ 4 / ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ) := by
  have hq := Fintype.one_lt_card (α := k)
  have hm : (absK k (squareT k K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absK_pos k _).ne'
  rw [Complex.cpow_add _ _ hm, absK_square hdeg, parameter_zpow hq 4 s,
    parameter_zpow hq 4, zpow_ofNat, zpow_ofNat]
  rw [show parameter (Fintype.card k) ((↑(n+1 : ℕ) : ℂ)/2) =
    (Fintype.card k : ℂ) ^ (-((↑(n+1 : ℕ) : ℂ)/2)) from rfl, ← Complex.cpow_ofNat_mul, show (4 : ℂ) * -(↑(n+1 : ℕ) / 2) =
    -((↑(2*(n+1) : ℕ)) : ℂ) by push_cast; ring, Complex.cpow_neg, Complex.cpow_natCast,
    Nat.cast_pow, div_eq_mul_inv]

set_option maxHeartbeats 3800000 in
noncomputable def inducing (ψ : Kˣ →* ℂˣ) (k : Type) [Field k] [Fintype k]
    [Algebra (LaurentSeries k) K] [Module.Finite (LaurentSeries k) K]
    (n : ℕ) (s : ℂ) (a : Kˣ) :=
  (ψ a : ℂ) * ((absK k a : ℂ) ^ (s + ((↑(n+1 : ℕ) : ℂ)/2)))

set_option maxHeartbeats 3800000 in
theorem inducing_scale (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (ψ : Kˣ →* ℂˣ) (n : ℕ) (s : ℂ) (a : Kˣ) :
    inducing ψ k n s (squareT k K * a) =
      ((ψ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 /
        ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)) * inducing ψ k n s a := by
  unfold inducing
  rw [map_mul, Units.val_mul, absK_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
    (absK_pos k _).le (absK_pos k _).le, modulus_square hdeg]
  ring

end Scale


section Recurrence
variable {k K V : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
    [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
    {σ : K ≃ₐ[LaurentSeries k] K} {n l : ℕ}
    [AddCommGroup V] [Module ℂ V]
    {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}

set_option maxHeartbeats 3800000 in
def Covariant (τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)) (ψ : Kˣ →* ℂˣ)
    (f : ℂ → bigU σ n → V) : Prop :=
  ∀ s : ℂ, ∀ (m : bigU σ n) (a : Kˣ) (h : smallGroup σ n), Levi m a h →
    ∀ u ∈ unip σ n, ∀ g, f s (m * u * g) = inducing ψ k n s a • τ h (f s g)

set_option maxHeartbeats 3800000 in
theorem split_coordinates (hi : Function.Involutive σ)
    {p : bigU σ n} (hp : p ∈ parabolic σ n) :
    ∃ (m : bigU σ n) (a : Kˣ) (h : smallGroup σ n), Levi m a h ∧
      (a : K) = p.val.val 0 0 ∧ h.val.val = innerBlock p.val.val ∧
      ∃ u ∈ unip σ n, p = m * u := by
  obtain ⟨m,a,h,hL,u,hu,hp'⟩ := split_parabolic hi hp
  obtain ⟨up,ua,uh⟩ := radical_shape hu
  refine ⟨m,a,h,hL,?_,?_,u,hu,hp'⟩
  · rw [hp',mul_first _ _ (parabolic_col up),hL.1,ua,mul_one]
  · rw [hp',parabolic_block_mul (levi_in_P hL) up,uh,Matrix.mul_one]
    exact (Matrix.ext (hL.2.2.1)).symm

set_option maxHeartbeats 3800000 in
theorem Covariant.compare (hf : Covariant τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    {p p' : bigU σ n} (hp : p ∈ parabolic σ n) (hp' : p' ∈ parabolic σ n)
    (ha : p.val.val 0 0 = tpow k K 2 * p'.val.val 0 0)
    (hh : ∀ i j : Fin n, p.val.val (mid n i) (mid n j) = p'.val.val (mid n i) (mid n j))
    (s : ℂ) (v : bigU σ n) :
    f s (p*v) = ((ψ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 /
      ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)) • f s (p'*v) := by
  obtain ⟨m, a, h, he, hd,hb, u, hu, heq⟩ := split_coordinates (aut_involutive hdeg σ) hp
  obtain ⟨m', a', h', he', hd', hb',u', hu', heq'⟩ := split_coordinates (aut_involutive hdeg σ) hp'
  have haa : a = squareT k K * a' := by
    apply Units.ext
    change (a : K) = tpow k K 2 * (a' : K)
    rw [hd,hd',ha]
  have hhh : h = h' := Subtype.ext (Units.ext (hb.trans ((Matrix.ext hh).trans hb'.symm)))
  rw [heq,heq',hf _ _ _ _ he _ hu,hf _ _ _ _ he' _ hu',haa,hhh,inducing_scale hdeg,mul_smul]

set_option maxHeartbeats 3800000 in
theorem Covariant.step (hf : Covariant τ ψ f)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    {w v : bigU σ n} (hw : Flip w) {e : unip σ n ≃* unip σ n} (he : Dilates e)
    (hL : ∀ s g, ∀ t ∈ congruence σ n (tpow k K l), f s (g*t*v) = f s (g*v))
    {u : unip σ n} (h : GoodChart (l+2) u ∨ GoodChart (l+2) (e u)) (s : ℂ) :
    f s (w*u.val*v) = ((ψ (squareT k K) : ℂ) * parameter (Fintype.card k) s ^ 4 /
      ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)) • f s (w*(e u).val*v) := by
  have hi := aut_involutive hdeg σ
  obtain ⟨ha,hb⟩ := GoodChart.twice he h
  obtain ⟨t,ht,hp,hc,hd⟩ := lower_chart hi hw ha
  obtain ⟨t',ht',hp',hc',hd'⟩ := lower_chart hi hw hb
  rw [← hL s (w*u.val) t ht, ← hL s (w*(e u).val) t' ht']
  apply hf.compare hdeg hp hp'
  · rw [hc,hc',(he.xz u).2,map_mul,tpow_fixed,mul_inv,← mul_assoc,
      mul_inv_cancel₀ (tpow_ne k K 2),one_mul]
  · intro i j
    rw [hd,hd',(he.xz u).1,(he.xz u).1,(he.xz u).2,map_mul,tpow_fixed,
      show tpow k K 2 = _ from tpow_add k K 1 1]
    have ht := tpow_ne k K 1
    have hz := ha.1
    field_simp

end Recurrence

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
variable (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
include hdeg hσ

set_option maxHeartbeats 3800000 in
theorem levi_bound (S : Set (smallGroup σ n ⧸ smallCompact σ n)) (hS : S.Finite) :
    ∃ C : ℕ, ∀ h : smallGroup σ n, (h : smallGroup σ n ⧸ smallCompact σ n) ∈ S →
      ∀ i j, tpow k K C * h.val.val i j ∈ ints k K := by
  classical
  letI : Fintype S := hS.fintype
  let I := S × Fin n × Fin n
  let a (i : I) := (Quotient.out i.1.val).val.val i.2.1 i.2.2
  choose b hb using fun i => eventually_deep hdeg hσ (a i) 0
  let C := Finset.univ.sup b
  have hc (i : I) : tpow k K C * a i ∈ ints k K :=
    (hb i C (Finset.le_sup (f := b) (Finset.mem_univ _))).mem (tpow_mem k K 0)
  refine ⟨C, fun h hh i j => ?_⟩
  let c : S := ⟨h,hh⟩
  let g := Quotient.out c.val
  let v := g⁻¹ * h
  have hv : v ∈ smallCompact σ n := QuotientGroup.eq.mp (QuotientGroup.out_eq' c.val)
  have he : g.val.val * v.val.val = h.val.val := congrArg
    (fun y : smallGroup σ n => y.val.val) (mul_inv_cancel_left g h)
  rw [← he, Matrix.mul_apply, Finset.mul_sum]
  apply (ints k K).sum_mem
  intro d _
  rw [← mul_assoc]
  exact (ints k K).mul_mem (hc (c,i,d))
    (HigherRank.integral_entries (k := k) (A := smallGroup σ n) (g := v) hv d j)

set_option maxHeartbeats 3800000 in
theorem row_or_deep {w p y : bigU σ n} {u : unip σ n}
    (hw : Flip w) (hp : p ∈ parabolic σ n) (he : w * u.val = p * y)
    (hy : y ∈ bigK σ n) (B : ℕ) :
    AtDepth k B (σ (p.val.val 0 0)) ∨
      ((∀ i, tpow k K B * horizontal u i ∈ ints k K) ∧ tpow k K B * centerEntry u ∈ ints k K) := by
  by_cases hh : AtDepth k B (σ (p.val.val 0 0))
  · exact .inl hh
  right
  let s := σ (p.val.val 0 0)
  have hs : s ≠ 0 := left_ne_zero_of_mul ((corners hp).trans_ne one_ne_zero)
  have hr : tpow k K B / s ∈ ints k K := by
    rcases integral_or_inv hdeg σ hσ (s / tpow k K B) with h | h
    · exact (hh ⟨_,h,(mul_div_cancel₀ _ (tpow_ne k K B)).symm⟩).elim
    rwa [inv_div] at h
  have hx (j) : tpow k K B * u.val.val.val 0 j ∈ ints k K := by
    have h := (ints k K).mul_mem hr (integral_entries hy (far n) j)
    rw [compact_row hw hp he,← mul_assoc, div_mul_cancel₀ _ hs] at h
    exact h
  refine ⟨fun i => ?_, hx (far n)⟩
  have h := (ints k K).neg_mem (conjugate_integral σ (hx (mid n i.rev)))
  rwa [top_entry (aut_involutive hdeg σ), Fin.rev_rev, map_mul, tpow_fixed, map_neg,
    aut_involutive hdeg σ, mul_neg,neg_neg] at h

omit hdeg hσ [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  [Fintype k] in
set_option maxHeartbeats 3800000 in
theorem bound_hits (hi : Function.Involutive σ) {e : unip σ n ≃* unip σ n}
    (he : Dilates e) {u : unip σ n} {B : ℕ} (l : ℕ)
    (hx : ∀ i, tpow k K B * horizontal u i ∈ ints k K)
    (hz : tpow k K B * centerEntry u ∈ ints k K) :
    e^[B+l] u ∈ rootLevel σ n l := by
  rw [at_root hi]
  have hh (i : Fin n) (r : ℕ) :
      horizontal (e^[r] u) i = tpow k K r * horizontal u i := by
    simpa only [offset, horizontal, Matrix.sub_apply, Matrix.one_apply_ne (mid_ne_far i),
      sub_zero,speed,mid_ne_zero,false_and,↓reduceIte,mul_one] using he.iter u (mid n i) (far n) r
  have hzz (r : ℕ) : centerEntry (e^[r] u) = tpow k K (r*2) * centerEntry u := by
    simpa only [offset, centerEntry, Matrix.sub_apply, Matrix.one_apply_ne (zero_ne_far n),
      sub_zero,speed,and_self,↓reduceIte] using he.iter u 0 (far n) r
  constructor
  · intro i
    rw [hh,Nat.add_comm B l,tpow_add,mul_assoc]
    exact ⟨_,hx i,rfl⟩
  · rw [hzz,show (B+l)*2 = l + ((B+l)+B) by omega,tpow_add,tpow_add,mul_assoc,mul_assoc]
    exact ⟨_,(ints k K).mul_mem (tpow_mem _ _ _) hz,rfl⟩

set_option maxHeartbeats 3800000 in
theorem outside_chart {w : bigU σ n} (hw : Flip w) {e : unip σ n ≃* unip σ n}
    (he : Dilates e) (l C : ℕ) (u : unip σ n) {p y : bigU σ n}
    (hp : p ∈ parabolic σ n) (heq : w * u.val = p * y) (hy : y ∈ bigK σ n)
    (hc : ∀ i j, tpow k K C * p.val.val (mid n i) (mid n j) ∈ ints k K) :
    GoodChart (l+2) u ∨ e^[(l+2)+(l+2)+C+l] u ∈ rootLevel σ n l := by
  rcases row_or_deep hdeg hσ hw hp heq hy ((l+2)+(l+2)+C) with a | ⟨x,z⟩
  · exact Or.inl (chart_of_depth hdeg hσ (by omega) hw hp heq hy hc a)
  · exact Or.inr (bound_hits (aut_involutive hdeg σ) he l x z)

end UnitaryV4

namespace UnitaryV4
variable {G : Type} [Group G]
set_option maxHeartbeats 3800000 in
theorem quotient_contraction (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d) :
    ∃ E : (G ⧸ D) ≃ (G ⧸ D) × Fin d, ∀ x : G, (E x).1 = (e x : G ⧸ D) := by
  let H := D.map e.toMonoidHom
  have hrel (x y : G) : QuotientGroup.leftRel D x y ↔ QuotientGroup.leftRel H (e x) (e y) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    exact (Subgroup.mem_map_iff_mem e.injective).symm
  let A : (G ⧸ D) ≃ (G ⧸ H) := Quotient.congr e.toEquiv hrel
  have hj : Nat.card (D ⧸ H.subgroupOf D) = d := hi
  have : Finite (D ⧸ H.subgroupOf D) := Nat.finite_of_card_ne_zero (hj.trans_ne hd.ne')
  let B := Finite.equivFinOfCardEq hj
  exact ⟨(A.trans (Subgroup.quotientEquivProdOfLE he)).trans
    (Equiv.prodCongr (Equiv.refl _) B), fun _ => rfl⟩

set_option maxHeartbeats 3800000 in
theorem contraction_exceptions (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d) (m : ℕ) :
    ∃ t : Finset (G ⧸ D), ∀ x : G, e^[m] x ∈ D → (x : G ⧸ D) ∈ t := by
  classical
  obtain ⟨E, hE⟩ := quotient_contraction D e he hi hd
  induction m with
  | zero =>
    refine ⟨{((1:G) : G ⧸ D)}, fun x hx => ?_⟩
    rw [Finset.mem_singleton, QuotientGroup.eq, mul_one]
    exact D.inv_mem hx
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(t ×ˢ (Finset.univ : Finset (Fin d))).image E.symm, fun x hx => ?_⟩
    rw [Function.iterate_succ_apply] at hx
    exact Finset.mem_image.mpr ⟨E x, Finset.mem_product.mpr
      ⟨by rw [hE]; exact ht _ hx, Finset.mem_univ _⟩, E.symm_apply_apply _⟩


end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

open HigherRank (defect parameter Escapes)
variable {V : Type} [Fintype k] [Module.Finite (LaurentSeries k) K]
  [Algebra.IsSeparable (LaurentSeries k) K] [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w v : bigU σ n} {l : ℕ}
  {e : unip σ n ≃* unip σ n}

abbrev Cells (σ : K ≃ₐ[LaurentSeries k] K) (n l : ℕ) := unip σ n ⧸ rootLevel σ n l

set_option maxHeartbeats 3800000 in
noncomputable def sample (w v : bigU σ n) (f : ℂ → bigU σ n → V) (l : ℕ)
    (s : ℂ) (i : Cells σ n l) := f s (w * i.out.val * v)

set_option maxHeartbeats 3800000 in
theorem sample_eq (hf : ∀ s g, ∀ t ∈ congruence σ n (tpow k K l), f s (g*t*v) = f s (g*v))
    (w : bigU σ n) (s : ℂ) (x : unip σ n) :
    sample w v f l s x = f s (w * x.val * v) := by
  let c : Cells σ n l := x
  have hc : (c.out : Cells σ n l) = x := QuotientGroup.out_eq' c
  have h : c.out.val⁻¹ * x.val ∈ congruence σ n (tpow k K l) := (show c.out⁻¹ * x ∈ rootLevel σ n l from QuotientGroup.eq.mp hc)
  have he := hf s (w*c.out.val) _ h
  rw [mul_assoc w, mul_inv_cancel_left] at he
  exact he.symm

set_option maxHeartbeats 3800000 in
theorem choose_rows (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (w : bigU σ n) (l : ℕ) :
    ∃ (p y : Cells σ n l → bigU σ n), (∀ i, p i ∈ parabolic σ n) ∧
      (∀ i, y i ∈ bigK σ n) ∧ ∀ i : Cells σ n l, w*i.out.val = p i * y i := by
  choose p hp y hy he using fun i : Cells σ n l => iwasawa hdeg hσ (w*i.out.val)
  exact ⟨p,y,hp,hy,he⟩

set_option maxHeartbeats 3800000 in
theorem change_sample {p y : Cells σ n l → bigU σ n}
    (hy : ∀ i, y i ∈ bigK σ n) (he : ∀ i : Cells σ n l, w*i.out.val = p i * y i) (x : unip σ n) :
    ∃ t ∈ bigK σ n, w * x.val = p x * t := by
  let c : Cells σ n l := x
  have hc : (c.out : Cells σ n l) = x := QuotientGroup.out_eq' c
  have hd : c.out.val⁻¹ * x.val ∈ congruence σ n (tpow k K l) := (show c.out⁻¹ * x ∈ rootLevel σ n l from QuotientGroup.eq.mp hc)
  refine ⟨y c * (c.out.val⁻¹ * x.val), (bigK σ n).mul_mem (hy c) hd.1, ?_⟩
  change w*x.val = p c * _
  rw [← mul_assoc, ← he c,mul_assoc w,mul_inv_cancel_left]

set_option maxHeartbeats 3800000 in
theorem compact_escape (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) (hv : v ∈ bigK σ n) (hf : Covariant τ ψ f)
    (hfin : (f 0 '' (bigK σ n : Set (bigU σ n))).Finite)
    (hflat : ∀ s t, ∀ g ∈ bigK σ n, f s g = f t g)
    (hl : 2 ≤ l)
    (hL : ∀ s g, ∀ t ∈ congruence σ n (tpow k K l), f s (g*t*v) = f s (g*v))
    (he : Dilates e)
    (P : Cells σ n l → Cells σ n l)
    (hP : ∀ x : unip σ n, P x = (e x : Cells σ n l)) :
    Escapes (smallCompact σ n) τ
      (defect (Fintype.card k) (Fintype.card k ^ (2*(n+1))) (ψ (squareT k K) : ℂ) P
        (sample w v f l)) := by
  classical
  obtain ⟨p,y,hp,hy,hx⟩ := choose_rows hdeg hσ w l
  choose m a r hm ha hr b hb hmb using
    fun i => split_coordinates (aut_involutive hdeg σ) (hp i)
  let V₀ := fun i => f 0 (y i*v)
  refine HigherRank.escape_of_recursion V₀ r ?_ ?_ ?_
  · apply hfin.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(bigK σ n).mul_mem (hy i) hv,rfl⟩
  · intro s i
    refine ⟨inducing ψ k n s (a i),?_⟩
    rw [sample,hx i,hmb i,mul_assoc (m i * b i),hf _ _ _ _ (hm i) _ (hb i),
        hflat s 0 _ ((bigK σ n).mul_mem (hy i) hv)]
  · intro S hS
    obtain ⟨C,hC⟩ := levi_bound hdeg hσ S hS
    let T := (l+2)+(l+2)+C+l
    have hcount := dilation_index ho hdeg hσ hl he
    obtain ⟨t, ht⟩ := contraction_exceptions _ e (he.into l) hcount (by positivity) (T+1)
    have good (x : unip σ n) (hs : (r x : smallGroup σ n ⧸ smallCompact σ n) ∈ S)
        (hn : e^[T] x ∉ rootLevel σ n l) : GoodChart (l+2) x := by
      obtain ⟨z,hz,hz'⟩ := change_sample hy hx x
      refine (outside_chart hdeg hσ hw he l C x (hp x) hz' hz ?_).resolve_right hn
      intro i j
      have h := hC (r x) hs i j
      rw [hr] at h
      exact h
    refine ⟨t,?_⟩
    intro s i hi hs
    induction i using QuotientGroup.induction_on with
    | _ x =>
      rw [hP] at hs ⊢
      rw [sample_eq hL,sample_eq hL]
      apply hf.step hdeg hw he hL
      rcases hs with hs | hs
      · refine .inl (good x hs (fun h => hi (ht _ ?_)))
        rw [Function.iterate_succ_apply']
        exact he.into l ⟨_,h,rfl⟩
      · refine .inr (good (e x) hs (fun h => hi (ht _ ?_)))
        rw [Function.iterate_succ_apply]
        exact h

end UnitaryV4


namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

set_option maxHeartbeats 3800000 in
theorem radical_of_shape {u : bigU σ n} (hp : u ∈ parabolic σ n)
    (ha : u.val.val 0 0 = 1) (hb : innerBlock u.val.val = 1) : u ∈ unip σ n := by
  refine Subgroup.subset_closure ⟨hp,?_,?_⟩
  · intro i
    rcases cases3 i with rfl | rfl | ⟨i,rfl⟩
    · exact ha
    · simpa only [ha,map_one,one_mul] using corners hp
    · change innerBlock u.val.val i i = 1
      rw [hb,Matrix.one_apply_eq]
  · intro i j hij
    change innerBlock u.val.val i j = 0
    rw [hb, Matrix.one_apply_ne hij]

set_option maxHeartbeats 3800000 in
theorem P_conjugates {m u : bigU σ n} (hm : m ∈ parabolic σ n) (hu : u ∈ unip σ n) :
    m * u * m⁻¹ ∈ unip σ n := by
  obtain ⟨hp,ha,hb⟩ := radical_shape hu
  have hi := (parabolic σ n).inv_mem hm
  have hmu := (parabolic σ n).mul_mem hm hp
  apply radical_of_shape ((parabolic σ n).mul_mem hmu hi)
  · rw [mul_first _ _ (parabolic_col hi),mul_first _ _ (parabolic_col hp),ha,mul_one,
      ← mul_first m _ (parabolic_col hi), mul_inv_cancel, Subgroup.coe_one,Units.val_one,
      Matrix.one_apply_eq]
  · rw [parabolic_block_mul hmu hi,parabolic_block_mul hm hp,hb, Matrix.mul_one,
      ← parabolic_block_mul hm hi,mul_inv_cancel,Subgroup.coe_one,Units.val_one,one_inner]

set_option maxHeartbeats 3800000 in
theorem P_normalizes {m : bigU σ n} (hm : m ∈ parabolic σ n) :
    m ∈ Subgroup.normalizer (unip σ n : Set (bigU σ n)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  exact ⟨P_conjugates hm,fun hx => by
    simpa only [inv_inv, ← mul_assoc,inv_mul_cancel, one_mul,inv_mul_cancel_right] using
      P_conjugates ((parabolic σ n).inv_mem hm) hx⟩

set_option maxHeartbeats 3800000 in
def pad (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n+2)) (Fin (n+2)) K :=
  Matrix.of fun i j =>
    if h : 0 < i.val ∧ i.val < n+1 ∧ 0 < j.val ∧ j.val < n+1 then
      A ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩
    else pin i j

variable (A : Matrix (Fin n) (Fin n) K)

set_option maxHeartbeats 3800000 in
theorem pad_zero (j) : pad A 0 j = pin 0 j := by simp [pad]
set_option maxHeartbeats 3800000 in
theorem pad_zero' (j) : pad A j 0 = pin j 0 := by simp [pad]
set_option maxHeartbeats 3800000 in
theorem pad_far (j) : pad A (far n) j = pin (far n) j := by simp [pad,far]
set_option maxHeartbeats 3800000 in
theorem pad_far' (j) : pad A j (far n) = pin j (far n) := by simp [pad,far]
set_option maxHeartbeats 3800000 in
theorem pad_mid (i j) : pad A (mid n i) (mid n j) = A i j := by
  simp [pad,mid,i.isLt,j.isLt]

set_option maxHeartbeats 3800000 in
theorem pad_gram (ha : Gram σ A) : Gram σ (pad A) := by
  intro i j
  rw [pair3]
  rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;>
    rcases cases3 j with rfl | rfl | ⟨j,rfl⟩ <;>
    simp only [pairing,pad_zero,pad_zero',pad_far,pad_far',pad_mid,
      zero_rev,far_rev,mid_rev,pin,mid_inj,mid_ne_zero,zero_ne_mid,mid_ne_far,far_ne_mid,
      zero_ne_far,far_ne_zero,↓reduceIte,map_zero,map_one,zero_mul,mul_zero,one_mul,
      Finset.sum_const_zero,add_zero,zero_add]
  exact ha i j

set_option maxHeartbeats 3800000 in
theorem pad_near {l : ℕ} {h : smallGroup σ n} (hs : HigherRank.AtLevel k l h)
    (i j : Fin (n+2)) : AtDepth k l ((pad h.val.val - 1) i j) := by
  rw [Matrix.sub_apply, Matrix.one_apply, pad, Matrix.of_apply]
  split
  · rename_i hd
    let a : Fin n := ⟨i.val-1,by omega⟩
    let b : Fin n := ⟨j.val-1,by omega⟩
    have he : i = j ↔ a = b := by simp only [a,b,Fin.ext_iff];omega
    rw [if_congr he rfl rfl]
    exact hs a b
  · rw [pin,sub_self];exact Deep.zero _

set_option maxHeartbeats 3800000 in
theorem pad_open {l : ℕ} {h : smallGroup σ n} (hs : HigherRank.AtLevel k l h) :
    ∃ t ∈ congruence σ n (tpow k K l), Levi t 1 h ∧ t.val.val = pad h.val.val := by
  have hg := pad_gram h.val.val ((gram_iff σ _ anti_apply _).mp (preserves σ _ h.property))
  let M := pad h.val.val
  let t : Matrix.GeneralLinearGroup (Fin (n+2)) K :=
    ⟨M,reflection σ M,mul_eq_one_comm.mp (gram_inv hg),gram_inv hg⟩
  let g : bigU σ n := ⟨t,Subgroup.subset_closure ((gram_iff σ _ form_apply _).mpr hg)⟩
  have hn : Near (tpow k K l) g := pad_near hs
  have he : g.val.val = pad h.val.val := rfl
  refine ⟨g,⟨near_compact (tpow_mem _ _ _) hn,hn⟩,⟨?_,?_,?_,?_⟩,he⟩
  · rw [he,pad_zero,pin_same];rfl
  · change g.val.val (far n) (far n) = _
    rw [he,pad_far,pin_same];simp
  · exact pad_mid _
  · intro i j hu
    rw [he,pad,Matrix.of_apply,dite_eq_right (by omega),pin,ite_eq_right (by omega)]

set_option maxHeartbeats 3800000 in
theorem pad_torus {m t : bigU σ n} (hm : m.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    (ht : t.val.val = pad A) : m * t = t * m := by
  apply Subtype.ext
  apply Units.ext
  change m.val.val * t.val.val = t.val.val * m.val.val
  rw [hm,ht]
  ext i j
  rw [diagonal_mul,mul_diagonal,pad,Matrix.of_apply]
  split
  · unfold torus
    split_ifs <;> first | omega | simp
  · by_cases hij : i = j
    · subst j; simp
    simp [pin,hij]

set_option maxHeartbeats 3800000 in
theorem Flip.first {w : bigU σ n} (hw : Flip w) (j : Fin (n+2)) :
    w.val.val 0 j = pin (far n) j := by
  rw [hw,pin]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro (h | h | h)
    · exact Fin.ext h.2.symm
    · have he : (0 : Fin (n+2)).val = 0 := rfl; have := h.1; omega
    · exact (Nat.lt_irrefl 0 h.1).elim
  · rintro rfl
    exact .inl ⟨rfl,rfl⟩

set_option maxHeartbeats 3800000 in
theorem Flip.symm {w : bigU σ n} (hw : Flip w) (i j : Fin (n+2)) :
    w.val.val i j = w.val.val j i := by
  rw [hw,hw]
  split_ifs <;> first | rfl | omega

set_option maxHeartbeats 3800000 in
theorem pad_W {w t : bigU σ n} (hw : Flip w) (ht : t.val.val = pad A) :
    t * w = w * t := by
  apply Subtype.ext
  apply Units.ext
  change t.val.val * w.val.val = w.val.val * t.val.val
  rw [ht]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => enter [2,a,2]; rw [hw.symm]
  rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;>
    rcases cases3 j with rfl | rfl | ⟨j,rfl⟩ <;>
    simp only [hw.first,hw.last,hw.middle,pin,ite_mul,mul_ite,one_mul,mul_one,
      zero_mul,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] <;>
    simp only [pad_zero,pad_zero',pad_far,pad_far',pin,mid_ne_zero,zero_ne_mid,
      mid_ne_far,far_ne_mid,zero_ne_far,far_ne_zero,↓reduceIte]

end UnitaryV4

namespace UnitaryV4
variable {G : Type} [Group G] {N : Subgroup G}
set_option maxHeartbeats 3800000 in
theorem normalizing_equiv {v : G} (hv : v ∈ Subgroup.normalizer (N : Set G)) :
    ∃ e : N ≃* N, ∀ x, (e x).val = v*x.val*v⁻¹ := by
  have hi := (Subgroup.normalizer (N : Set G)).inv_mem hv
  let e : N ≃* N := {
    toFun := fun x => ⟨_, (Subgroup.mem_normalizer_iff.mp hv x.val).mp x.property⟩
    invFun := fun x => ⟨_, (Subgroup.mem_normalizer_iff.mp hi x.val).mp x.property⟩
    left_inv := by intro x; apply Subtype.ext; dsimp only; group
    right_inv := by intro x; apply Subtype.ext; dsimp only; group
    map_mul' := by intro x y; apply Subtype.ext; simp only [Subgroup.coe_mul]; group }
  exact ⟨e, fun _ => rfl⟩


end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable {G ι V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 3800000 in
def Sym (τ : G →* (V ≃ₗ[ℂ] V)) (P : ι → ι) (o : ι)
    (F : ℂ → ι → V) (h : G) :=
  ∃ r : ι ≃ ι, r o = o ∧ (∀ i, r (P i) = P (r i)) ∧ ∀ s i, τ h (F s i) = F s (r i)

set_option maxHeartbeats 3800000 in
theorem sym_closure {τ : G →* (V ≃ₗ[ℂ] V)} {P : ι → ι} {o : ι} {F : ℂ → ι → V}
    (S : Set G) (h : ∀ g ∈ S, Sym τ P o F g) {g : G} (hg : g ∈ Subgroup.closure S) :
    Sym τ P o F g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact ⟨Equiv.refl _,rfl,fun _ => rfl, fun s i => by rw [map_one]; rfl⟩
  | mul g t _ _ ha hb =>
    obtain ⟨r,hr,hp,he⟩ := ha
    obtain ⟨u,hu,hq,hf⟩ := hb
    refine ⟨u.trans r, by simp [hr,hu], fun i => by simp [hp,hq], fun s i => ?_⟩
    rw [map_mul]
    change τ g (τ t (F s i)) = _
    rw [hf,he]; rfl
  | inv g _ ha =>
    obtain ⟨r,hr,hp,he⟩ := ha
    refine ⟨r.symm, r.symm_apply_eq.mpr hr.symm,fun i => ?_,fun s i => ?_⟩
    · apply r.injective
      rw [hp,r.apply_symm_apply,r.apply_symm_apply]
    · apply (τ g).injective
      rw [HigherRank.rep_mul, mul_inv_cancel, map_one, he, r.apply_symm_apply]
      rfl

variable {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ}
  {f : ℂ → bigU σ n → V} {w m v : bigU σ n} {l : ℕ} {e : unip σ n ≃* unip σ n}

set_option maxHeartbeats 3800000 in
theorem radical_perm {t : bigU σ n} (ht : t ∈ congruence σ n (tpow k K l))
    (hp : t ∈ parabolic σ n) :
    ∃ a : unip σ n ≃* unip σ n, (∀ u, (a u).val = t*u.val*t⁻¹) ∧
      ∃ r : Cells σ n l ≃ Cells σ n l, ∀ u : unip σ n, r u = (a u : Cells σ n l) := by
  obtain ⟨a,ha⟩ := normalizing_equiv (P_normalizes hp)
  have heq (x y : unip σ n) :
      QuotientGroup.leftRel (rootLevel σ n l) x y ↔
      QuotientGroup.leftRel (rootLevel σ n l) (a x) (a y) := by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply,← map_inv,← map_mul]
    let H := congruence σ n (tpow k K l)
    change (x⁻¹ * y).val ∈ H ↔ (a (x⁻¹ * y)).val ∈ H
    rw [ha]
    exact ⟨fun hx => H.mul_mem (H.mul_mem ht hx) (H.inv_mem ht),fun h =>
      by simpa only [inv_mul_cancel_right,inv_mul_cancel_left] using
        H.mul_mem (H.inv_mem ht) (H.mul_mem h ht)⟩
  exact ⟨a,ha,Quotient.congr a.toEquiv heq, fun _ => rfl⟩

set_option maxHeartbeats 3800000 in
theorem compact_sym [Fintype k] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (hw : Flip w) (hf : Covariant τ ψ f)
    (hL : ∀ s g, ∀ t ∈ congruence σ n (tpow k K l), f s (g*t*v) = f s (g*v))
    (hm : m.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    (he : ∀ u, (e u).val = m*u.val*m⁻¹)
    (P : Cells σ n l → Cells σ n l) (hP : ∀ u : unip σ n, P u = (e u : Cells σ n l))
    (h : smallGroup σ n) (hh : HigherRank.AtLevel k l h) :
    Sym τ P ((1 : unip σ n) : Cells σ n l) (sample w v f l) h := by
  obtain ⟨t,ht,hlev,hpad⟩ := pad_open hh
  obtain ⟨a,ha,r,hr⟩ := radical_perm ht (levi_in_P hlev)
  have comm := pad_torus _ hm hpad
  have comm' := pad_W _ hw hpad
  have eqa (u) : a (e u) = e (a u) := by
    apply Subtype.ext
    rw [ha,he,he,ha]
    have h' : t⁻¹ * m⁻¹ = m⁻¹ * t⁻¹ := by rw [← mul_inv_rev,comm,mul_inv_rev]
    calc
      _ = (t*m)*u.val*(m⁻¹*t⁻¹) := by group
      _ = (m*t)*u.val*(t⁻¹*m⁻¹) := by rw [comm,h']
      _ = _ := by group
  refine ⟨r,by rw [hr,map_one],?_,?_⟩
  · intro i
    induction i using QuotientGroup.induction_on with
    | _ u => rw [hP,hr,hr,hP,eqa]
  · intro s i
    induction i using QuotientGroup.induction_on with
    | _ u =>
      rw [hr,sample_eq hL,sample_eq hL,ha,show w * (t*u.val*t⁻¹) =
        t*(w*u.val)*t⁻¹ by rw [← mul_assoc,← mul_assoc,← comm',mul_assoc t w]]
      rw [hL _ _ _ ((congruence _ _ _).inv_mem ht)]
      have hact := hf s t 1 h hlev 1 ((unip σ n).one_mem) (w*u.val*v)
      rw [mul_one,← mul_assoc] at hact
      have hi : inducing ψ k n s 1 = 1 := by
        simp [inducing,absK]
      rw [hact,hi,one_smul]

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

open HigherRank (OpenAt Dilation parameter)
variable {V : Type} [Fintype k] [Module.Finite (LaurentSeries k) K]
  [Algebra.IsSeparable (LaurentSeries k) K] [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w v : bigU σ n} {l : ℕ}

set_option maxHeartbeats 3800000 in
theorem compact_dilation (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) (hv : v ∈ bigK σ n) (hf : Covariant τ ψ f)
    (hfin : (f 0 '' (bigK σ n : Set (bigU σ n))).Finite)
    (hflat : ∀ s t, ∀ g ∈ bigK σ n, f s g = f t g)
    (hl : 2 ≤ l)
    (hL : ∀ s g, ∀ t ∈ congruence σ n (tpow k K l), f s (g*t*v) = f s (g*v)) :
    Dilation (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ
      (Fintype.card k) (ψ (squareT k K) : ℂ) (sample w v f l) := by
  classical
  obtain ⟨m,e,hm,hem,he⟩ := dilation_data (n := n) σ
  let D := rootLevel σ n l
  let d := Fintype.card k ^ (2*(n+1))
  have hd : 0 < d := by unfold d; positivity
  have hidx := dilation_index ho hdeg hσ hl he
  obtain ⟨E,hE⟩ := quotient_contraction D e (he.into l) hidx hd
  let P := fun i => (E i).1
  let o : Cells σ n l := (1 : unip σ n)
  have hP (x : unip σ n) : P x = (e x : Cells σ n l) := hE x
  have hpo : P o = o := by unfold o; rw [hP,map_one]
  have hit (i : Cells σ n l) : ∃ j : ℕ, P^[j] i = o := by
    induction i using QuotientGroup.induction_on with
    | _ x =>
      obtain ⟨j,hj⟩ := he.reaches hdeg hσ l x
      have step (s : ℕ) : P^[s] (x : Cells σ n l) = (e^[s] x : Cells σ n l) := by
        induction s with
        | zero => rfl
        | succ s ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,hP]
      refine ⟨j,?_⟩
      unfold o
      rw [step,QuotientGroup.eq,mul_one]
      exact D.inv_mem hj
  refine ⟨d,hd,P,E,fun _ => rfl,o,hpo,hit,?_,
    compact_escape ho hdeg hσ hw hv hf hfin hflat hl hL he P hP⟩
  let S := {h : smallGroup σ n | h ∈ smallCompact σ n ∧ HigherRank.AtLevel k l h}
  have hS : OpenAt k (smallGroup σ n) (Subgroup.closure S) :=
    ⟨(Subgroup.closure_le _).mpr (fun _ h => h.1), l,by omega,
      fun _ h₁ h₂ => Subgroup.subset_closure (show _ ∈ S from ⟨h₁,h₂⟩)⟩
  apply HigherRank.fixed_symmetry E (fun _ => rfl) hpo hit _ hS
  intro h hh
  exact sym_closure S (fun t ht => compact_sym hw hf hL hm hem P hP t ht.2) hh

end UnitaryV4
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (OpenAt AtLevel)
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
set_option maxHeartbeats 3800000 in
theorem small_matrix {n : ℕ} (σ : K ≃ₐ[LaurentSeries k] K)
    (A B : Matrix (Fin n) (Fin n) K)
    (ha : ∀ i j, A i j ∈ ints k K) (hb : ∀ i j, B i j ∈ ints k K)
    (hab : A * B = 1) (hu : (A.map σ).transpose * anti n K * A = anti n K) :
    ∃ h ∈ smallCompact σ n, h.val.val = A := by
  let R := ints k K
  let a : Matrix (Fin n) (Fin n) R := of fun i j => ⟨_, ha i j⟩
  let b : Matrix (Fin n) (Fin n) R := of fun i j => ⟨_, hb i j⟩
  have he : a * b = 1 := by
    ext i j
    change ((a * b).map R.subtype) i j = ((1 : Matrix (Fin n) (Fin n) R).map R.subtype) i j
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrArg (fun m : Matrix (Fin n) (Fin n) K => m i j) hab
  let g : Matrix.GeneralLinearGroup (Fin n) R := ⟨a, b, he, mul_eq_one_comm.mp he⟩
  let h := Matrix.GeneralLinearGroup.map R.subtype g
  have hh : h ∈ smallGroup σ n := Subgroup.subset_closure hu
  exact ⟨⟨h, hh⟩, ⟨g, rfl⟩, rfl⟩


variable [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
set_option maxHeartbeats 3800000 in
theorem close_small (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (g : smallGroup σ n) (l : ℕ) :
    ∃ m : ℕ, ∀ u : smallGroup σ n, HigherRank.AtLevel k m u → HigherRank.AtLevel k l (g*u*g⁻¹) := by
  classical
  let f := fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
    g.val.val p.1.1 p.1.2 * (g⁻¹).val.val p.2.1 p.2.2
  choose b hb using fun p => eventually_deep hdeg hσ (f p) l
  let m := Finset.univ.sup b
  refine ⟨m, ?_⟩
  intro u hu i j
  rw [← Matrix.one_apply]
  change Deep k _ ((g.val.val * u.val.val * (g⁻¹).val.val - 1) i j)
  rw [show g.val.val * u.val.val * (g⁻¹).val.val - 1 =
      g.val.val * (u.val.val - 1) * (g⁻¹).val.val by
    rw [mul_sub, mul_one, sub_mul, show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv],
    Matrix.mul_apply]
  apply deep_sum
  intro a _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply deep_sum
  intro c _
  obtain ⟨y, hy, he⟩ := hu c a
  rw [Matrix.sub_apply,Matrix.one_apply]
  have hd := hb ((i,c),(a,j)) m (Finset.le_sup (f := b) (Finset.mem_univ _))
  rw [he]
  change Deep k (tpow k K l) (g.val.val i c * (tpow k K m * y) * (g⁻¹).val.val a j)
  rw [show g.val.val i c * (tpow k K m * y) * (g⁻¹).val.val a j =
        tpow k K m * f ((i,c),(a,j)) * y by dsimp only [f];ring]
  exact hd.mul hy

end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

open HigherRank (OpenAt AtLevel)
set_option maxHeartbeats 3800000 in
theorem level_compact {l : ℕ} {g : smallGroup σ n} (h : AtLevel k l g) :
    g ∈ smallCompact σ n := by
  have hg := (gram_iff σ _ anti_apply _).mp (preserves σ _ g.property)
  have ha (i j) : g.val.val i j ∈ ints k K := by
    have hm := (show Deep k (tpow k K l) _ from h i j).mem (tpow_mem _ _ _)
    have hh : (if i = j then (1:K) else 0) ∈ ints k K := by split <;> simp
    simpa only [sub_add_cancel] using (ints k K).add_mem hm hh
  obtain ⟨t,ht,he⟩ := small_matrix σ g.val.val (reflection σ g.val.val) ha
    (fun i j => conjugate_integral σ (ha j.rev i.rev))
    (mul_eq_one_comm.mp (gram_inv hg)) (preserves σ _ g.property)
  exact (show t = g from Subtype.ext (Units.ext he)) ▸ ht

set_option maxHeartbeats 3800000 in
theorem conjugate_open [Fintype k] [Module.Finite (LaurentSeries k) K]
    [Algebra.IsSeparable (LaurentSeries k) K]
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (t : smallGroup σ n) {L : Subgroup (smallGroup σ n)}
    (hL : OpenAt k (smallGroup σ n) L) :
    ∃ D, OpenAt k (smallGroup σ n) D ∧ ∀ u ∈ D, t⁻¹*u*t ∈ L := by
  obtain ⟨_,l,_,ht⟩ := hL
  obtain ⟨m,hm⟩ := close_small hdeg hσ t⁻¹ l
  let D := smallCompact σ n ⊓ L.comap (MulAut.conj t⁻¹).toMonoidHom
  have hd (u) (hu : AtLevel k (m+1) u) : t⁻¹*u*t ∈ L := by
    have h : AtLevel k m u := fun i j =>
      (tpow_dvd (Nat.le_succ _)).trans (hu i j)
    have hv := hm u h
    rw [inv_inv] at hv
    exact ht _ (level_compact hv) hv
  refine ⟨D,⟨inf_le_left,m+1,by omega,fun u h hu => ⟨h,?_⟩⟩,?_⟩
  · change t⁻¹*u*(t⁻¹)⁻¹ ∈ L
    rw [inv_inv]
    exact hd u hu
  · intro u hu
    have hh : t⁻¹*u*(t⁻¹)⁻¹ ∈ L := hu.2
    rwa [inv_inv] at hh

end UnitaryV4

namespace HigherRank
variable {G V ι κ : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {H : Subgroup G → Prop} {τ : G →* (V ≃ₗ[ℂ] V)} {C : Subgroup G}
  {q : ℕ} {a : ℂ} {F : ℂ → ι → V}

set_option maxHeartbeats 3800000 in
theorem Dilation.transfer (hf : Dilation C H τ q a F)
    (E : κ ≃ ι) (t : G) (z : ℂ → ℂ)
    (open_conj : ∀ L, H L → ∃ L', H L' ∧ ∀ u ∈ L', t⁻¹*u*t ∈ L)
    (B : ℂ → κ → V) (hB : ∀ s i, B s i = z s • τ t (F s (E i))) :
    Dilation C H τ q a B := by
  classical
  obtain ⟨d,hd,p,e,he,o,ho,hp,⟨L,hL,hcut⟩,A,hA,hesc⟩ := hf
  let r := fun i => E.symm (p (E i))
  have step (s i) : defect q d a r B s i = z s • τ t (defect q d a p F s (E i)) := by
    simp only [defect,hB,r,E.apply_symm_apply,map_sub,map_smul,smul_sub]
    rw [smul_comm (z s)]
  refine ⟨d,hd,r,(E.trans e).trans (Equiv.prodCongr E.symm (Equiv.refl _)),
    fun i => congrArg E.symm (he (E i)),E.symm o,?_,?_,?_,A,hA,?_⟩
  · simp only [r,E.apply_symm_apply,ho]
  · intro i
    obtain ⟨m,hm⟩ := hp (E i)
    have hit (j : ℕ) : E (r^[j] i) = p^[j] (E i) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        simp only [r,E.apply_symm_apply,ih]
    exact ⟨m,E.injective (by rw [hit,hm,E.apply_symm_apply])⟩
  · obtain ⟨L',hL',hu⟩ := open_conj L hL
    refine ⟨L',hL',fun b => ?_⟩
    obtain ⟨D,hD,hfix⟩ := hcut (b.image E)
    refine ⟨D.image E.symm,fun i hi => Finset.mem_image.mpr
      ⟨E i,hD (Finset.mem_image_of_mem _ hi),E.symm_apply_apply _⟩,fun s u h => ?_⟩
    rw [Finset.sum_image E.symm.injective.injOn]
    simp only [step,E.apply_symm_apply,← Finset.smul_sum,← map_sum,map_smul]
    have hh := congrArg (τ t) (hfix s _ (hu u h))
    rw [rep_mul,← mul_assoc,mul_inv_cancel_left, ← rep_mul] at hh
    rw [hh]
  · intro S hS
    let R := (fun c : G ⧸ C => t⁻¹ • c) '' S
    obtain ⟨D,hD⟩ := hesc R (hS.image _)
    refine ⟨D.image E.symm,fun s i hi => ?_⟩
    have hnot : E i ∉ D := fun h => hi (Finset.mem_image.mpr ⟨E i,h,E.symm_apply_apply _⟩)
    let W := Submodule.span ℂ {w | ∃ v ∈ A, ∃ g : G, (g : G ⧸ C) ∉ S ∧ w = τ g v}
    have hsub : Submodule.span ℂ {w | ∃ v ∈ A, ∃ g : G, (g : G ⧸ C) ∉ R ∧ w = τ g v} ≤
        W.comap (τ t).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,g,hg,rfl⟩
      change τ t (τ g v) ∈ W
      refine Submodule.subset_span ⟨v,hv,t*g,?_,rep_mul t g v⟩
      intro ht
      apply hg
      refine ⟨(t*g : G),ht,?_⟩
      change ((t⁻¹*(t*g) : G) : G ⧸ C) = g
      rw [inv_mul_cancel_left]
    rw [step]
    exact W.smul_mem _ (hsub (hD s _ hnot))

end HigherRank

namespace UnitaryV4
open HigherRank (fiber)
section Reindexing
variable {G : Type} [Group G]
set_option maxHeartbeats 3800000 in
theorem fiber_rel (N L : Subgroup G) (w g : G) (x y : N) :
    x⁻¹ * y ∈ fiber N L g ↔
    (w * x.val * g)⁻¹ * (w * y.val * g) ∈ L := by
  rw [show (w * x.val * g)⁻¹ * (w * y.val * g) = g⁻¹ * (x.val⁻¹ * y.val) * g by group]
  constructor
  · rintro ⟨a, ha, he⟩
    change g * a * g⁻¹ = x.val⁻¹ * y.val at he
    rw [← he, show g⁻¹ * (g * a * g⁻¹) * g = a by group]
    exact ha
  · intro h
    refine ⟨_, h, ?_⟩
    change g * (g⁻¹ * (x.val⁻¹ * y.val) * g) * g⁻¹ = x.val⁻¹ * y.val
    group

set_option maxHeartbeats 3800000 in
theorem fiber_congr (N L : Subgroup G) {V : Type} (F : G → V)
    (hF : ∀ g, ∀ h ∈ L, F (g * h) = F g) (w g : G) (x y : N)
    (he : (x : N ⧸ fiber N L g) = y) : F (w * x.val * g) = F (w * y.val * g) := by
  have h := (fiber_rel N L w g x y).mp (QuotientGroup.eq.mp he)
  exact (hF (w * x.val * g) _ h).symm.trans (by rw [mul_inv_cancel_left])

/- Translation of the unipotent variable, including the non-normal
quotients and the arbitrary representatives chosen by Quotient.out. -/
set_option maxHeartbeats 3800000 in
theorem reindex (N L : Subgroup G) (w m k : G) (u : N)
    (hm : m ∈ Subgroup.normalizer (N : Set G)) :
    ∃ E : (N ⧸ fiber N L (m * u.val * k)) ≃ (N ⧸ fiber N L k),
      ∀ {V : Type} (F : G → V), (∀ g, ∀ h ∈ L, F (g * h) = F g) →
      ∀ c, F (w * (Quotient.out c).val * (m * u.val * k)) =
        F ((w * m * w⁻¹) * (w * (Quotient.out (E c)).val * k)) := by
  have hm' := Subgroup.mem_normalizer_iff.mp
    ((Subgroup.normalizer (N : Set G)).inv_mem hm)
  let e : N ≃ N := {
    toFun := fun x => ⟨m⁻¹ * x.val * m * u.val, N.mul_mem (by
      simpa only [inv_inv] using (hm' x.val).mp x.property) u.property⟩
    invFun := fun x => ⟨m * (x.val * u.val⁻¹) * m⁻¹,
      (Subgroup.mem_normalizer_iff.mp hm _).mp (N.mul_mem x.property (N.inv_mem u.property))⟩
    left_inv := by intro x; apply Subtype.ext; dsimp; group
    right_inv := by intro x; apply Subtype.ext; dsimp; group }
  have he (x : N) : w * x.val * (m * u.val * k) =
      (w * m * w⁻¹) * (w * (e x).val * k) := by
    simp only [e, Equiv.coe_fn_mk]
    group
  have heq (x y : N) : QuotientGroup.leftRel (fiber N L (m * u.val * k)) x y ↔
      QuotientGroup.leftRel (fiber N L k) (e x) (e y) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, fiber_rel N L w,
      fiber_rel N L w, he, he, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let E := Quotient.congr e heq
  refine ⟨E, ?_⟩
  intro V F hF c
  rw [he]
  let F' : G → V := fun a => F ((w * m * w⁻¹) * a)
  have hF' : ∀ g, ∀ h ∈ L, F' (g * h) = F' g := by
    intro g h hh
    unfold F'
    rw [← mul_assoc, hF _ _ hh]
  apply fiber_congr N L F' hF' w k (e c.out) (E c).out
  rw [QuotientGroup.out_eq']
  exact congrArg E (QuotientGroup.out_eq' c)

end Reindexing
section CompactFiber
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ}
set_option maxHeartbeats 3800000 in
theorem fiber_compact {v : bigU σ n} (hv : v ∈ bigK σ n) (l : ℕ) :
    fiber (unip σ n) (congruence σ n (tpow k K l)) v = rootLevel σ n l := by
  ext u
  constructor
  · rintro ⟨x, hx, he⟩
    change v*x*v⁻¹ = u.val at he
    change u.val ∈ congruence σ n (tpow k K l)
    rw [← he]
    exact ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hv hx.1) ((bigK σ n).inv_mem hv),
      hx.2.conjugate hv⟩
  · intro h
    change u.val ∈ congruence σ n (tpow k K l) at h
    have hi := (bigK σ n).inv_mem hv
    refine ⟨v⁻¹*u.val*v, ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hi h.1) hv, ?_⟩, ?_⟩
    · simpa only [inv_inv] using h.2.conjugate hi
    · change v * (v⁻¹*u.val*v) * v⁻¹ = u.val; group

end CompactFiber
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

open HigherRank (OpenAt AtLevel Dilation integrand weight fiber)
variable {w : bigU σ n}

set_option maxHeartbeats 3800000 in
theorem Flip.switch {t : bigU σ n} {a : Kˣ} {h : smallGroup σ n}
    (hw : Flip w) (hL : Levi t a h) : w*t*w⁻¹ ∈ parabolic σ n := by
  apply Subgroup.subset_closure
  intro i hi
  have hc (j) : (w⁻¹).val.val j 0 = pin (far n) j := by
    rw [inverse_entry,zero_rev,hw.last,pin_sigma,← pin_rev,zero_rev]
  have he : (w.val.val * t.val.val) i (far n) = 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (far n)]
    · have hi' : i ≠ 0 := fun h => by subst i;exact Nat.lt_irrefl _ hi
      rw [hw.symm, hw.last,pin,ite_eq_right hi'.symm,zero_mul]
    · intro j _ hj
      rw [hL.2.2.2 _ _ (.inr (.inr (.inr ⟨fun h => hj (Fin.ext h),rfl⟩))),mul_zero]
    · simp
  change (w.val.val * t.val.val * (w⁻¹).val.val) i 0 = 0
  rw [Matrix.mul_apply]
  simp only [hc,pin,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  exact he

variable {V : Type} [Fintype k] [Module.Finite (LaurentSeries k) K]
  [Algebra.IsSeparable (LaurentSeries k) K] [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {l : ℕ}

set_option maxHeartbeats 3800000 in
theorem all_dilations (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) (hf : Covariant τ ψ f)
    (hfin : (f 0 '' (bigK σ n : Set (bigU σ n))).Finite)
    (hflat : ∀ s t, ∀ g ∈ bigK σ n, f s g = f t g)
    (hl : 2 ≤ l)
    (hL : ∀ s g, ∀ t ∈ congruence σ n (tpow k K l), f s (g*t) = f s g) (g : bigU σ n) :
    Dilation (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ
      (Fintype.card k) (ψ (squareT k K) : ℂ) (integrand (bigK σ n) (unip σ n)
        (congruence σ n (tpow k K l)) w g f) := by
  let L := congruence σ n (tpow k K l)
  obtain ⟨m,a,h,hL₀,u,hu,v,hv,rfl⟩ := iwasawa_levi hdeg hσ g
  have hLv (s x) (t) (ht : t ∈ L) : f s (x*t*v) = f s (x*v) := by
    have hi := (bigK σ n).inv_mem hv
    have h : v⁻¹*t*v ∈ congruence σ n (tpow k K l) := by
      refine ⟨(bigK σ n).mul_mem ((bigK σ n).mul_mem hi ht.1) hv, ?_⟩
      simpa only [inv_inv] using ht.2.conjugate hi
    rw [show x*t*v = x*v*(v⁻¹*t*v) by group,hL _ _ _ h]
  have hcompact : Dilation (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ
      (Fintype.card k) (ψ (squareT k K) : ℂ)
      (fun s (i : unip σ n ⧸ fiber (unip σ n) L v) => f s (w*i.out.val*v)) := by
    unfold L
    rw [fiber_compact hv]
    exact compact_dilation ho hdeg hσ hw hv hf hfin hflat hl hLv
  obtain ⟨E,hE⟩ := reindex (unip σ n) L w m v ⟨u,hu⟩ (P_normalizes (levi_in_P hL₀))
  obtain ⟨m',a',t,ht,u',hu',he⟩ :=
    split_parabolic (aut_involutive hdeg σ) (hw.switch hL₀)
  refine hcompact.transfer E t
    (fun s => weight (bigK σ n) (unip σ n) L (m*u*v) * inducing ψ k n s a')
    (fun L hL => conjugate_open hdeg hσ t hL) _ ?_
  intro s i
  change weight (bigK σ n) (unip σ n) L (m*u*v) •
    f s (w*i.out.val*(m*(⟨u,hu⟩ : unip σ n).val*v)) = _
  rw [hE (f s) (hL s),he,hf _ _ _ _ ht _ hu',mul_smul]

set_option maxHeartbeats 3800000 in
theorem select_level {L : Subgroup (bigU σ n)}
    (hL : OpenAt k (bigU σ n) L) :
    ∃ l : ℕ, 2 ≤ l ∧ congruence σ n (tpow k K l) ≤ L ∧
      OpenAt k (bigU σ n) (congruence σ n (tpow k K l)) := by
  obtain ⟨_,r,_,hr⟩ := hL
  refine ⟨r+2,by omega,?_,congruence_le _ _ _,r+2,by omega,?_⟩
  · intro x hx
    refine hr x hx.1 (fun i j => ?_)
    have h := (hx.2.weaken (tpow_dvd (show r ≤ r+2 by omega))) i j
    rw [Matrix.sub_apply, Matrix.one_apply] at h
    exact h
  · intro x hx hh
    refine ⟨hx,fun i j => ?_⟩
    rw [Matrix.sub_apply, Matrix.one_apply]
    exact hh i j

end UnitaryV4

namespace HigherRank
/- The two operators, convergence on a common half-plane, rational continuation
   and the pole bound with the exact v4 congruence hypotheses. -/
set_option maxHeartbeats 3800000 in
theorem rational_pair_v4 : (
∀ (k : Type) [Field k] [Fintype k] (hodd : Fintype.card k % 2 = 1)
  (K : Type) [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K]
  (hdeg : Module.finrank (LaurentSeries k) K = 2) [Algebra.IsSeparable (LaurentSeries k) K]
  (σ : K ≃ₐ[LaurentSeries k] K) (hσ : σ ≠ AlgEquiv.refl) (n : ℕ) (hn2 : 2 ≤ n),
let F := LaurentSeries k
let q : ℕ := Fintype.card k
let O_F : Subring F := LaurentSeries.powerSeries_as_subring k
let O_K : Subring K := (integralClosure O_F K).toSubring
let J : Matrix (Fin (n + 2)) (Fin (n + 2)) K := Matrix.of (fun i j => if i.1 + j.1 = n + 1 then (1 : K) else 0)
let U : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 2)) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * J * g.val = J }
let K0 : Subgroup U := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap U.subtype
let Jn : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => if i.1 + j.1 + 1 = n then (1 : K) else 0)
let Un : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) :=
  Subgroup.closure { g | (g.val.map σ).transpose * Jn * g.val = Jn }
let Un0 : Subgroup Un := ((Matrix.GeneralLinearGroup.map O_K.subtype).range).comap Un.subtype
let IsOpenUn : Subgroup Un → Prop := fun L =>
  L ≤ Un0 ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ h : Un, h ∈ Un0 →
    (∀ i j : Fin n, ∃ y ∈ O_K, h.1.val i j - (if i = j then 1 else 0) = (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → h ∈ L
let IsOpenU : Subgroup U → Prop := fun Kf =>
  Kf ≤ K0 ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ h : U, h ∈ K0 →
    (∀ i j : Fin (n + 2), ∃ y ∈ O_K, h.1.val i j - (if i = j then 1 else 0) = (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → h ∈ Kf
let P : Subgroup U := Subgroup.closure { g : U | ∀ i : Fin (n + 2), 0 < i.1 → g.1.val i ⟨0, Nat.zero_lt_succ _⟩ = 0 }
let midIdx : Fin n → Fin (n + 2) := fun i => ⟨i.1 + 1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n + 1))⟩
let N : Subgroup U := Subgroup.closure { g : U | g ∈ P ∧ (∀ i : Fin (n + 2), g.1.val i i = 1) ∧
  (∀ i j : Fin n, i ≠ j → g.1.val (midIdx i) (midIdx j) = 0) }
let N0 : Subgroup N := K0.comap N.subtype
let normK : Kˣ → ℝ := fun a =>
  let x : F := Algebra.norm F (a : K)
  (q : ℝ) ^ (-(WithTop.untop (HahnSeries.orderTop x) (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))))
let isLevi : U → Kˣ → Un → Prop := fun m a h =>
  m.1.val ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = (a : K) ∧
  m.1.val ⟨n + 1, Nat.lt_succ_self _⟩ ⟨n + 1, Nat.lt_succ_self _⟩ = (σ (a : K))⁻¹ ∧
  (∀ i j : Fin n, m.1.val (midIdx i) (midIdx j) = h.1.val i j) ∧
  (∀ i j : Fin (n + 2), (i.1 = 0 ∧ j.1 ≠ 0) ∨ (i.1 ≠ 0 ∧ j.1 = 0) ∨ (i.1 = n + 1 ∧ j.1 ≠ n + 1) ∨ (i.1 ≠ n + 1 ∧ j.1 = n + 1) → m.1.val i j = 0)
let isW0 : U → Prop := fun w =>
  ∀ i j : Fin (n + 2), w.1.val i j =
    if (i.1 = 0 ∧ j.1 = n + 1) ∨ (i.1 = n + 1 ∧ j.1 = 0) ∨ (0 < i.1 ∧ i.1 < n + 1 ∧ i = j) then 1 else 0
∀ (χ : Kˣ →* ℂˣ),
  (∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1) →
  (∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ, (∃ y ∈ O_K, (a : K) = 1 + (algebraMap F K (HahnSeries.single (r : ℤ) (1 : k))) * y) → χ a = 1) →
∀ (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Un →* (V ≃ₗ[ℂ] V)),
  let IsSmoothDual : (V →ₗ[ℂ] ℂ) → Prop := fun φ =>
    ∃ L : Subgroup Un, IsOpenUn L ∧ ∀ h ∈ L, ∀ w : V, φ (τ h w) = φ w
  (∀ v : V, ∃ L : Subgroup Un, IsOpenUn L ∧ ∀ h ∈ L, τ h v = v) →
  (∀ L : Subgroup Un, IsOpenUn L →
    Module.Finite ℂ (↥((⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)) : Submodule ℂ V))) →
  (Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ h : Un, ∀ v ∈ W, τ h v ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∃ B : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ), (∀ v : V, v ≠ 0 → 0 < (B v v).re ∧ (B v v).im = 0) ∧
    (∀ h : Un, ∀ v w : V, B (τ h v) (τ h w) = B v w)) →
  (∀ (v : V) (φ : V →ₗ[ℂ] ℂ), IsSmoothDual φ → Set.Finite { c : Un ⧸ Un0 | φ (τ (Quotient.out c) v) ≠ 0 }) →
∀ (w0 : U), isW0 w0 →
let FlatSec : (Kˣ →* ℂˣ) → (ℂ → U → V) → Prop := fun ψ f =>
  (∃ Kf : Subgroup U, IsOpenU Kf ∧ ∀ s : ℂ, ∀ g : U, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
  (∀ s : ℂ, ∀ (m : U) (a : Kˣ) (h : Un), isLevi m a h → ∀ u ∈ N, ∀ g : U,
    f s (m * u * g) = ((ψ a : ℂ) * ((normK a : ℂ) ^ (s + (((n + 1 : ℕ) : ℂ) / 2)))) • τ h (f s g)) ∧
  (∀ s₁ s₂ : ℂ, ∀ h ∈ K0, f s₁ h = f s₂ h)
let χdual : Kˣ →* ℂˣ :=
  { toFun := fun a => (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
let IsIntertwiner : (Kˣ →* ℂˣ) → Polynomial ℂ → ((ℂ → U → V) → (ℂ → U → V)) → Prop := fun ψ Q M =>
  ∀ f : ℂ → U → V, FlatSec ψ f →
    (∃ Kf : Subgroup U, IsOpenU Kf ∧ (∀ s g, ∀ h ∈ Kf, f s (g * h) = f s g) ∧
      ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → ∀ g : U,
        let Ng : Subgroup N := (Kf.map (MulAut.conj g).toMonoidHom).comap N.subtype
        let vol : ℂ := ((Nat.card (Ng ⧸ (N0.subgroupOf Ng)) : ℂ) / (Nat.card (N0 ⧸ (Ng.subgroupOf N0)) : ℂ))
        ∀ φ : V →ₗ[ℂ] ℂ, IsSmoothDual φ →
          Summable (fun u : N ⧸ Ng => vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
          φ (M f s g) = ∑' u : N ⧸ Ng, vol * φ (f s (w0 * (Quotient.out u).1 * g))) ∧
    (∀ g : U, ∀ φ : V →ₗ[ℂ] ℂ, IsSmoothDual φ →
      ∃ (kfg : ℤ) (Pfg : Polynomial ℂ),
        (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
          φ (M f s g) = ((q : ℂ) ^ (-s)) ^ kfg * (Polynomial.eval ((q : ℂ) ^ (-s)) Pfg / Polynomial.eval ((q : ℂ) ^ (-s)) Q)) ∧
        (∀ s₀ : ℂ, s₀.re = 0 →
          Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Pfg + 1))
∃ (Q : Polynomial ℂ) (M Mdual : (ℂ → U → V) → (ℂ → U → V)),
  Q ≠ 0 ∧ factor (χ (UnitaryV4.squareT k K) : ℂ) ∣ Q ∧
  factor (χdual (UnitaryV4.squareT k K) : ℂ) ∣ Q ∧
  IsIntertwiner χ Q M ∧ IsIntertwiner χdual Q Mdual) := by
  intro k _ _ hodd K _ _ _ hdeg _ σ hσ n hn F q O_F O_K J U K0 Jn Un Un0
    IsOpenUn IsOpenU P midIdx N N0 normK isLevi isW0 χ hχ hχs V _ _ τ
    IsSmoothDual sm adm irr hB cpt w0 hw FlatSec χdual IsIntertwiner
  let T := UnitaryV4.squareT k K
  let a := (χ T : ℂ)
  let b := (χdual T : ℂ)
  have ha : ‖a‖ = 1 := hχ T
  have hb : ‖b‖ = 1 := by
    change ‖(((χ (Units.map σ.toRingHom.toMonoidHom T))⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val,norm_inv,hχ,inv_one]
  have iwasawa : ∀ x : U, ∃ m a h, isLevi m a h ∧ ∃ u ∈ N, ∃ y ∈ K0, x = m * u * y :=
    fun x => UnitaryV4.iwasawa_levi hdeg hσ x
  obtain ⟨B, hp, inv⟩ := hB
  have pos : ∀ v, v ≠ 0 → 0 < (B v v).re := fun v hv => (hp v hv).1
  have hq : 1 < q := Fintype.one_lt_card
  have fi : ∀ L : Subgroup Un, IsOpenUn L → (L.subgroupOf Un0).FiniteIndex :=
    fun L hl => open_index (k := k) (A := Un) L hl
  have fin : ∀ L : Subgroup U, IsOpenU L → (L.subgroupOf K0).FiniteIndex :=
    fun L hl => open_index (k := k) (A := U) L hl
  have inputs (ψ : Kˣ →* ℂˣ) (z : ℂ)
      (hz : (ψ = χ ∧ z = a) ∨ (ψ = χdual ∧ z = b)) :
      Input IsOpenUn τ q z IsOpenU K0 N w0 (FlatSec ψ) := by
    intro f hf
    constructor
    · intro x φ _
      obtain ⟨m,c,h,hm,u,hu,y,hy,rfl⟩ := iwasawa x
      let j : ℤ := WithTop.untop (HahnSeries.orderTop (Algebra.norm F (c : K)))
        (HahnSeries.orderTop_ne_top.mpr (Algebra.norm_ne_zero_iff.mpr c.ne_zero))
      refine section_laurent hq (fun s => f s (m * u * y)) j (ψ c : ℂ)
        (((n + 1 : ℕ) : ℂ) / 2) (τ h (f 0 y)) ?_ φ
      intro s
      exact (hf.2.1 s m c h hm u hu y).trans (congrArg
        (fun v : V => ((ψ c : ℂ) * ((normK c : ℂ) ^ (s + (((n + 1 : ℕ) : ℂ) / 2)))) • τ h v)
        (hf.2.2 s 0 y hy))
    · obtain ⟨L,hl,hfix⟩ := hf.1
      have hvalues := finite_values (fin L hl) (f 0) (hfix 0)
      obtain ⟨l,hl',hle,hd⟩ :=
        UnitaryV4.select_level (k := k) (σ := σ) (n := n) (L := L) hl
      have hL : ∀ s g, ∀ t ∈ UnitaryV4.congruence σ n (UnitaryV4.tpow k K l),
          f s (g*t) = f s g := fun s g t ht => hfix s g t (hle ht)
      refine ⟨_,hd,hL,fun x => Dilation.weak fi sm cpt ?_⟩
      have he : z = (ψ T : ℂ) := by
        rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
      rw [he]
      exact UnitaryV4.all_dilations (σ := σ) (n := n) (τ := τ) (ψ := ψ) (w := w0)
        (f := f) hodd hdeg hσ hw hf.2.1 hvalues hf.2.2 hl' hL x
  obtain ⟨Q,hQ,dl,dr,simple⟩ := common_denominator a b
  obtain ⟨M,hM⟩ := construct B pos inv sm adm hq ha (inputs χ a (.inl ⟨rfl,rfl⟩)) dl simple
  obtain ⟨D,hD⟩ := construct B pos inv sm adm hq hb (inputs χdual b (.inr ⟨rfl,rfl⟩)) dr simple
  exact ⟨Q,M,D,hQ,dl,dr,hM,hD⟩

end HigherRank
