import Mathlib
import Conjectures.LanglandsBridges.BridgeV3EisensteinHeightShellDominance

namespace EOC
open Filter Topology Finset
open scoped Classical

variable {n : ℕ}

def region (u : Fin n → ℝ) (t : ℝ) :=
  {x : Fin n → ℂ | ∀ j, x j ≠ 0 ∧ |Real.log ‖x j‖ + t * u j| < 1}

noncomputable def ctr (u : Fin n → ℝ) (t : ℝ) : Fin n → ℂ :=
  fun j => (Real.exp (-(t * u j)) : ℝ)

theorem center_in (u : Fin n → ℝ) (t : ℝ) : ctr u t ∈ region u t := by
  intro j
  constructor
  · exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  unfold ctr
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp,
    neg_add_cancel,abs_zero]
  exact zero_lt_one

theorem exp_z (x : ℝ) (z : ℤ) : Real.exp (z * x) = Real.exp x ^ z := by
  have a := Real.exp_log (zpow_pos (Real.exp_pos x) z)
  rwa [Real.log_zpow,Real.log_exp] at a

theorem reg_open (u : Fin n → ℝ) (t : ℝ) : IsOpen (region u t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ j, y j ≠ 0 ∧ |Real.log ‖y j‖ + t * u j| < 1
  apply eventually_all.mpr
  intro j
  have h1 : ContinuousAt (fun y : Fin n → ℂ => y j) x := (continuous_apply j).continuousAt
  have h2 := h1.norm.log (norm_ne_zero_iff.mpr (hx j).1)
  exact (h1.eventually_ne (hx j).1).and
    ((h2.add continuousAt_const).abs.eventually (gt_mem_nhds (hx j).2))

theorem center_eval (u : Fin n → ℝ) (t : ℝ) (v : Fin n → ℤ)
    (zero : ∑ j, u j * (v j : ℝ) = 0) : (∏ j, ctr u t j ^ v j) = 1 := by
  have eq : (∑ j, (v j : ℝ) * -(t * u j)) = 0 := by
    rw [show (∑ j, (v j : ℝ) * -(t * u j)) = -t * ∑ j, u j * (v j : ℝ) from by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring, zero, mul_zero]
  have r : (∏ j, Real.exp (-(t * u j)) ^ v j) = 1 := by
    simp only [← exp_z,← Real.exp_sum,eq,Real.exp_zero]
  simpa only [Complex.ofReal_prod,Complex.ofReal_zpow,Complex.ofReal_one,ctr]
    using congrArg Complex.ofReal r

theorem shell_estimate {u : Fin n → ℝ} {t : ℝ} {x : Fin n → ℂ}
    (ht : 0 ≤ t) (hx : x ∈ region u t) (v : Fin n → ℤ)
    {D L A B d : ℝ} {k : ℕ} {c : ℂ}
    (hc : ‖c‖ ≤ A * B ^ k) (hl : (∑ j, |(v j : ℝ)|) ≤ D + L * k)
    (hw : (k : ℝ) - d ≤ ∑ j, u j * (v j : ℝ)) :
    ‖c * ∏ j, x j ^ v j‖ ≤ A * Real.exp (D + t*d) * (B * Real.exp (L-t)) ^ k := by
  have b : (∑ j, (v j : ℝ) * Real.log ‖x j‖) ≤
      D + t*d + (k : ℝ) * (L-t) := by
    have aux : (∑ j, (v j : ℝ) * Real.log ‖x j‖) + t * (∑ j, u j * (v j : ℝ))
        ≤ ∑ j, |(v j : ℝ)| := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      rw [show (v j : ℝ) * Real.log ‖x j‖ + t * (u j * (v j : ℝ)) =
        (v j : ℝ) * (Real.log ‖x j‖ + t * u j) from by ring]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j).2.le
    linarith only [aux,hl,mul_le_mul_of_nonneg_left hw ht]
  have eq : ‖∏ j, x j ^ v j‖ = Real.exp (∑ j, (v j : ℝ) * Real.log ‖x j‖) := by
    rw [norm_prod,Real.exp_sum]
    apply prod_congr rfl
    intro j _
    rw [norm_zpow,exp_z,Real.exp_log (norm_pos_iff.mpr (hx j).1)]
  rw [norm_mul]
  refine (mul_le_mul hc (eq.le.trans (Real.exp_le_exp.mpr b)) (norm_nonneg _)
    ((norm_nonneg _).trans hc)).trans_eq ?_
  rw [Real.exp_add (D + t*d),Real.exp_nat_mul,mul_pow]
  ring

theorem lead_open {I : Type} (u : Fin n → ℝ) (t : ℝ) (h : I → ℕ)
    (m : I → Fin n → ℤ) (c : I → ℂ)
    (hf : Set.Finite {i | h i = 0})
    (hw : ∀ i, h i = 0 → ∑ j, u j * (m i j : ℝ) = 0)
    {a : ℝ} (ha : a < ‖∑' i, if h i = 0 then c i else 0‖) :
    ∃ U, IsOpen U ∧ U.Nonempty ∧ U ⊆ region u t ∧
      ∀ x ∈ U, a ≤ ‖∑' i, if h i = 0 then c i * ∏ j, x j ^ m i j else 0‖ := by
  classical
  let y := ctr u t
  have hy : y ∈ region u t := center_in u t
  let f (x : Fin n → ℂ) := ∑' i, if h i = 0 then c i * ∏ j, x j ^ m i j else 0
  have eq : f y = ∑' i, if h i = 0 then c i else 0 := by
    apply tsum_congr
    intro i
    by_cases hi : h i = 0
    · simp [hi,y,center_eval u t _ (hw i hi)]
    simp [hi]
  have cont : ContinuousAt f y := by
    have ex : f = fun x => ∑ i ∈ hf.toFinset, c i * ∏ j, x j ^ m i j := by
      funext x
      refine (tsum_eq_sum (s := hf.toFinset) ?_).trans ?_
      · intro i hi
        have hne : h i ≠ 0 := by simpa using hi
        simp [hne]
      apply sum_congr rfl
      intro i hi
      have hi' : h i = 0 := by simpa using hi
      simp [hi']
    rw [ex]
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro i _
    apply tendsto_const_nhds.mul
    apply tendsto_finsetProd
    intro j _
    exact (continuous_apply j).continuousAt.zpow₀ (m i j) (Or.inl (hy j).1)
  rw [← eq] at ha
  have mem : {x | a < ‖f x‖} ∈ 𝓝 y := cont.norm (lt_mem_nhds ha)
  obtain ⟨U,sub,op,ym⟩ := mem_nhds_iff.mp (inter_mem ((reg_open u t).mem_nhds hy) mem)
  exact ⟨U,op,⟨y,ym⟩,fun _ xm => (sub xm).1,fun _ xm => le_of_lt (sub xm).2⟩

end EOC

namespace EOC
open scoped BigOperators
noncomputable def chi {n : ℕ} (x : Fin n → ℂ) (v : Fin n → ℤ) : ℂ := ∏ j, x j ^ v j
lemma chi_mul {n : ℕ} (x y : Fin n → ℂ) (v : Fin n → ℤ) :
    chi (x * y) v = chi x v * chi y v := by
  simp [chi, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
lemma chi_ne {n : ℕ} (x : Fin n → ℂ) (hx : ∀ j, x j ≠ 0) (v : Fin n → ℤ) : chi x v ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (hx j))
noncomputable def evAt {n : ℕ} (x : Fin n → ℂ) (hx : ∀ j, x j ≠ 0) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ {
    toFun := fun v => chi x v.toAdd
    map_one' := by simp [chi]
    map_mul' := by
      intro v w
      change chi x (v.toAdd + w.toAdd) = chi x v.toAdd * chi x w.toAdd
      simp only [chi, Pi.add_apply]
      simp_rw [zpow_add₀ (hx _)]
      exact Finset.prod_mul_distrib }
lemma evAt_single {n : ℕ} (x : Fin n → ℂ) (hx : ∀ j, x j ≠ 0) (v : Fin n → ℤ) (a : ℂ) :
    evAt x hx (AddMonoidAlgebra.single v a) = a * chi x v := by
  simp [evAt, AddMonoidAlgebra.lift_single]

lemma local_sep {n : ℕ} (U : Set (Fin n → ℂ)) (ho : IsOpen U) (hu : U.Nonempty)
    (a b : Fin n → ℤ) (hab : a ≠ b) :
    ∃ z : Fin n → ℂ, (∀ j, z j ≠ 0) ∧ chi z a ≠ chi z b ∧
      (U ∩ (fun y => z * y) ⁻¹' U).Nonempty := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := Function.ne_iff.mp hab
  let z : ℝ → Fin n → ℂ := fun r k => if k = j then (r : ℂ) else 1
  have hc : Continuous (fun r : ℝ => z r * x) := by
    apply continuous_pi
    intro k
    dsimp [z]
    split_ifs
    · fun_prop
    · fun_prop
  have hone : z 1 * x = x := by ext k; simp [z]
  have hn : (fun r : ℝ => z r * x) ⁻¹' U ∈ nhds (1 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa only [hone] using hx))
  obtain ⟨r, hr, hrU⟩ := (Filter.Eventually.and (show ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Ioi 1), 1 < r from self_mem_nhdsWithin)
    (nhdsWithin_le_nhds hn)).exists
  refine ⟨z r, ?_, ?_, x, hx, hrU⟩
  · intro k
    dsimp [z]
    split_ifs
    · exact_mod_cast (ne_of_gt (lt_trans zero_lt_one hr))
    · exact one_ne_zero
  · have hz (v : Fin n → ℤ) : chi (z r) v = (r : ℂ) ^ v j := by
      simp [chi, z, Finset.prod_ite_eq', Finset.mem_univ]
    rw [hz, hz]
    intro he
    apply hj
    apply (zpow_right_strictMono₀ hr).injective
    exact_mod_cast he

lemma sum_unique {n : ℕ} (s : Finset (Fin n → ℤ)) :
    ∀ (c : (Fin n → ℤ) → ℂ) (U : Set (Fin n → ℂ)), IsOpen U → U.Nonempty →
      (∀ x ∈ U, ∀ j, x j ≠ 0) →
      (∀ x ∈ U, ∑ v ∈ s, c v * chi x v = 0) → ∀ v ∈ s, c v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro c U ho hu hn he
    have hs : ∀ b ∈ s, c b = 0 := by
      intro b hb
      obtain ⟨z, hzn, hza, x, hx, hzx⟩ := local_sep U ho hu b a (by
        intro h; subst b; exact ha hb)
      let V := U ∩ (fun y => z * y) ⁻¹' U
      have hv : IsOpen V := ho.inter (ho.preimage (by fun_prop))
      have hcoeff : c b * chi z b - c b * chi z a = 0 := by
        apply ih (fun v => c v * chi z v - c v * chi z a) V hv ⟨x, hx, hzx⟩
          (fun y hy => hn y hy.1) _ b hb
        intro y hy
        have h1 := he (z * y) hy.2
        have h2 := he y hy.1
        simp only [Finset.sum_insert ha, chi_mul] at h1 h2
        have hcalc : (∑ v ∈ s, (c v * chi z v - c v * chi z a) * chi y v) =
            (∑ v ∈ s, c v * (chi z v * chi y v)) -
              chi z a * (∑ v ∈ s, c v * chi y v) := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
        rw [hcalc]
        linear_combination h1 - chi z a * h2
      exact (mul_eq_zero.mp (show c b * (chi z b - chi z a) = 0 by linear_combination hcoeff)).resolve_right
        (sub_ne_zero.mpr hza)
    have hca : c a = 0 := by
      obtain ⟨x, hx⟩ := hu
      have hh := he x hx
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun b hb => by rw [hs b hb, zero_mul]), add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right (chi_ne x (hn x hx) a)
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hca
    · exact hs v hv

theorem separate {n : ℕ} (Ω U : Set (Fin n → ℂ))
    (hn : ∀ x ∈ Ω, ∀ j, x j ≠ 0) (ho : IsOpen U) (hu : U.Nonempty) (hs : U ⊆ Ω) :
    ∃ ev : Ω → AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] ℂ,
      (∀ (x : Ω) v a, ev x (AddMonoidAlgebra.single v a) = a * ∏ j, x.val j ^ (v j : ℤ)) ∧
      ∀ p, p ≠ 0 → ∃ x : Ω, x.val ∈ U ∧ ev x p ≠ 0 := by
  classical
  refine ⟨fun x => evAt x.val (hn x.val x.property), ?_, ?_⟩
  · intro x v a; exact evAt_single _ _ _ _
  · intro p hp
    by_contra! he
    have hz : ∀ v ∈ p.coeff.support, p.coeff v = 0 := by
      apply sum_unique p.coeff.support (fun v => p.coeff v) U ho hu (fun x hx => hn x (hs hx))
      intro x hx
      have hev := he ⟨x, hs hx⟩ hx
      have hsum : evAt x (hn x (hs hx)) p = ∑ v ∈ p.coeff.support, p.coeff v * chi x v := by
        simp only [evAt, AddMonoidAlgebra.lift_apply, Finsupp.sum, smul_eq_mul]
        rfl
      exact hsum ▸ hev
    apply hp
    apply AddMonoidAlgebra.coeff_injective
    ext v
    by_cases hv : v ∈ p.coeff.support
    · exact hz v hv
    · exact Finsupp.notMem_support_iff.mp hv
end EOC

open EOC Filter Topology
set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.V3EisensteinOpenChamberFaithfulness : (by
  classical
  exact
    ∀ (n : ℕ) (G I : Type) (g₀ : G) (u : Fin n → ℝ)
      (h : G → I → ℕ) (m : G → I → Fin n → ℤ) (c : G → I → ℂ)
      (C : G → ℕ) (q : ℕ) (A D : G → ℝ) (B L : ℝ),
    let R := AddMonoidAlgebra ℂ (Fin n → ℤ)
    let χ := fun (x : Fin n → ℂ) (v : Fin n → ℤ) => ∏ j, x j ^ v j
    let F := fun (x : Fin n → ℂ) (g : G) (i : I) => c g i * χ x (m g i)
    let wt := fun (v : Fin n → ℤ) => ∑ j, u j * (v j : ℝ)
    1 ≤ q → 0 ≤ B → 0 ≤ L → (∀ g, 0 ≤ A g ∧ 0 ≤ D g) →
    (∀ g k, Set.Finite {i | h g i = k} ∧ Set.ncard {i | h g i = k} ≤ C g * q ^ k) →
    (∀ g i, ‖c g i‖ ≤ A g * B ^ h g i) →
    (∀ g i, (∑ j, |(m g i j : ℝ)|) ≤ D g + L * h g i) →
    (∀ g i, (h g i : ℝ) - D g ≤ wt (m g i)) →
    (∀ i, (h g₀ i : ℝ) ≤ wt (m g₀ i)) →
    (∀ i, h g₀ i = 0 → wt (m g₀ i) = 0) →
    (∑' i, if h g₀ i = 0 then c g₀ i else 0) ≠ 0 →
    ∃ T : ℝ, ∀ t : ℝ, T < t →
      let Ω := {x : Fin n → ℂ | ∀ j, x j ≠ 0 ∧ |Real.log ‖x j‖ + t * u j| < 1}
      IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ x ∈ Ω, ∀ g, Summable (fun i => ‖F x g i‖) ∧ Summable (F x g)) ∧
      ∃ (U : Set (Fin n → ℂ)), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧
        (∀ x ∈ U, (∑' i, F x g₀ i) ≠ 0) ∧
        ∃ ev : Ω → R →ₐ[ℂ] ℂ,
          (∀ (x : Ω) v a, ev x (AddMonoidAlgebra.single v a) = a * χ x.val v) ∧
          ∀ p : R, p ≠ 0 → ∃ x : Ω, x.val ∈ U ∧
            ev x p * (∑' i, F x.val g₀ i) ≠ 0) := by
  classical
  intro n G I g₀ u h m c C q A D B L R χ F wt hq hB _hL had hs hc hl hw hw₀ hz hne
  let r (t : ℝ) := Real.exp (L-t)
  have lim : Tendsto r atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (show Tendsto (fun t : ℝ => L-t) atTop atBot from by
      apply tendsto_atBot.2
      intro b
      filter_upwards [eventually_ge_atTop (L-b)] with t ht
      linarith)
  have small : ∀ᶠ t in atTop, (q : ℝ)*B*r t < 1 := by
    have hlim := lim.const_mul ((q : ℝ)*B)
    rw [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds zero_lt_one)
  let W := {z : ℝ × (Fin n → ℂ) // 0 ≤ z.1 ∧ (q : ℝ)*B*r z.1 < 1 ∧ z.2 ∈ region u z.1}
  let a := ‖∑' i, if h g₀ i = 0 then c g₀ i else 0‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hne)
  have bnd (z : W) (i : I) : ‖F z.val.2 g₀ i‖ ≤
      A g₀ * Real.exp (D g₀) * (B * r z.val.1) ^ h g₀ i := by
    have bound := shell_estimate z.property.1 z.property.2.2 (m g₀ i)
      (hc g₀ i) (hl g₀ i) (d := 0) (by rw [sub_zero]; exact hw₀ i)
    rw [mul_zero,add_zero] at bound
    exact bound
  obtain ⟨ε,hε,dom⟩ := (Conjectures.LanglandsBridges.BridgeV3EisensteinHeightShellDominance
    I W (h g₀) (C g₀) q (A g₀ * Real.exp (D g₀)) B (fun z => r z.val.1)
    (fun z => F z.val.2 g₀) hq (mul_nonneg (had g₀).1 (Real.exp_pos _).le)
    hB (hs g₀) (fun z => ⟨(Real.exp_pos _).le,z.property.2.1⟩) bnd).2 a ha
  obtain ⟨T,ok⟩ := eventually_atTop.1
    ((eventually_ge_atTop (0 : ℝ)).and (small.and (lim.eventually (gt_mem_nhds hε))))
  refine ⟨T,?_⟩
  intro t ht Ω
  obtain ⟨ht₀,hsm,he⟩ := ok t ht.le
  refine ⟨reg_open u t,⟨_,center_in u t⟩,?_,?_⟩
  · intro x hx g
    have law := Conjectures.LanglandsBridges.BridgeV3EisensteinHeightShellDominance
      I Unit (h g) (C g) q (A g * Real.exp (D g + t*D g)) B (fun _ => r t)
      (fun _ => F x g) hq (mul_nonneg (had g).1 (Real.exp_pos _).le)
      hB (hs g) (fun _ => ⟨(Real.exp_pos _).le,hsm⟩)
      (fun _ i => shell_estimate ht₀ (show x ∈ region u t from hx) (m g i)
        (hc g i) (hl g i) (hw g i))
    exact ⟨(law.1 ()).1,(law.1 ()).2.1⟩
  obtain ⟨U,op,ne,sub,lead⟩ := lead_open u t (h g₀) (m g₀) (c g₀) (hs g₀ 0).1 hz
    (half_lt_self (norm_pos_iff.mpr hne))
  have good (x) (xm : x ∈ U) : (∑' i, F x g₀ i) ≠ 0 := by
    let z : W := ⟨(t,x),ht₀,hsm,sub xm⟩
    exact norm_pos_iff.mp ((half_pos ha).trans_le (dom z he (lead x xm)))
  obtain ⟨ev,formula,sep⟩ := EOC.separate Ω U (fun x xm j => (xm j).1) op ne sub
  refine ⟨U,op,ne,sub,good,ev,formula,?_⟩
  intro p hp
  obtain ⟨x,xm,nz⟩ := sep p hp
  exact ⟨x,xm,mul_ne_zero nz (good _ xm)⟩
