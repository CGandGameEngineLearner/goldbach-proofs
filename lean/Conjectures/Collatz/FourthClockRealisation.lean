import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

private noncomputable def E62 {d B n : ℕ} (φ : Fin d → Fin B → ZMod n)
    (i j k l : Fin d) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ e, if φ i a + φ j b = φ k c + φ l e then (1:ℝ) else 0

private noncomputable def C62 {m d : ℕ} [NeZero m] (f : Fin d → ZMod m → ℝ)
    (i k : Fin d) (t : ZMod m) : ℝ := ∑ x, f i (x+t) * f k x

private noncomputable def P62 {m d B n : ℕ} (φ : Fin d → Fin B → ZMod n)
    (c : Fin d → ℝ) (f : Fin d → ZMod m → ℝ) (a : ZMod n × ZMod m) : ℝ :=
  ∑ i, ∑ b, if a.1 = φ i b then c i * f i a.2 else 0

private noncomputable def F62 {m n : ℕ} [NeZero m] [NeZero n]
    (p : ZMod n × ZMod m → ℝ) (t : ZMod m) : ℝ :=
  ∑ a : ZMod n × ZMod m, ∑ b : ZMod n × ZMod m, ∑ c : ZMod n × ZMod m, ∑ d : ZMod n × ZMod m,
    if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then p a * p b * p c * p d else 0

private noncomputable def G62 {m d : ℕ} [NeZero m]
    (E : Fin d → Fin d → Fin d → Fin d → ℝ) (c : Fin d → ℝ)
    (f : Fin d → ZMod m → ℝ) (t : ZMod m) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, E i j k l * (c i * c j * c k * c l) * C62 f i k t

private noncomputable def H62 (B : ℕ) : ℝ :=
  ∑ a : Fin B, ∑ b : Fin B, ∑ c : Fin B, ∑ e : Fin B,
    if a.val + b.val = c.val + e.val then (1:ℝ) else 0

private theorem energy62 (B : ℕ) : (B : ℝ)^4 ≤ 2 * B * H62 B := by
  let z := fun a b : Fin B => (⟨a.val+b.val,by omega⟩ : Fin (2*B))
  let N := fun x : Fin (2*B) => ∑ a, ∑ b, if x = z a b then (1:ℝ) else 0
  have law (g : Fin (2*B) → ℝ) :
      (∑ x, N x * g x) = ∑ a, ∑ b, g (z a b) := by
    simp only [N, Finset.sum_mul, ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp
  have h0 : (∑ x, N x) = (B:ℝ)^2 := by
    simpa [sq] using law (fun _ => 1)
  have h1 : (∑ x, N x ^ 2) = H62 B := by
    simp only [sq]
    rw [law]
    simp only [N,z,H62,Fin.mk.injEq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) N
  simpa [h0,h1,← pow_mul] using h

private theorem sizes62 (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ 0 < H62 B ∧ (d:ℝ)^4 * (B:ℝ)^2 < ε * H62 B := by
  obtain ⟨B,hb⟩ := exists_nat_gt (2 * (d:ℝ)^4 / ε)
  have hp : 0 < (B:ℝ) := lt_of_le_of_lt (by positivity) hb
  have hh := energy62 B
  have hz : 0 < H62 B := pos_of_mul_pos_right ((by positivity : 0 < (B:ℝ)^4).trans_le hh) (by positivity)
  refine ⟨B,by exact_mod_cast hp,hz,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*(B:ℝ))
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hb) (by positivity : 0 < (B:ℝ)^3)
  linarith only [h, mul_le_mul_of_nonneg_left hh he.le]

private theorem roots62 {d : ℕ} (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (B : ℕ) (hb : 0 < B) :
    ∃ L : ℝ, 0 < L ∧ ∃ c : Fin d → ℝ,
      (∀ i, 0 ≤ c i ∧ c i ≤ L) ∧ (∀ i, c i ^ 4 = L^4 * w i) ∧ (B:ℝ) * (∑ i, c i) = 1 := by
  let u := fun i => Real.sqrt (Real.sqrt (w i))
  have hu (i) : 0 ≤ u i := Real.sqrt_nonneg _
  have hw' (i) : u i ^ 4 = w i := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
    exact (congrArg (fun t : ℝ => t^2) (Real.sq_sqrt (Real.sqrt_nonneg (w i)))).trans (Real.sq_sqrt (hw i))
  have hu' (i) : u i ≤ 1 := by
    have hwi : w i ≤ 1 := (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans hs.le
    by_contra! h
    exact (not_lt_of_ge (le_trans (hw' i).le hwi)) (one_lt_pow₀ h (by decide : (4:ℕ) ≠ 0))
  have hp : 0 < ∑ i, u i := by
    by_contra! h
    have hzero (i) : u i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)).trans h) (hu i)
    have hl : ∑ i, w i = 0 := by simp_rw [← hw', hzero]; simp
    linarith
  let L := ((B:ℝ) * (∑ i, u i))⁻¹
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L, hl, fun i => L * u i, ?_, ?_, ?_⟩
  · exact fun i => ⟨mul_nonneg hl.le (hu i),mul_le_of_le_one_right hl.le (hu' i)⟩
  · intro i
    rw [mul_pow,hw']
  · rw [← Finset.mul_sum,mul_left_comm]
    exact inv_mul_cancel₀ (by positivity)

private theorem labelInject62 {d B : ℕ} {i j : Fin d} (h : i ≠ j)
    (a b c e : Fin B) (h₁ : a.val + b.val = c.val + e.val)
    (h₂ : i.val * (a.val + 1) + j.val * (b.val + 1) =
      i.val * (c.val + 1) + j.val * (e.val + 1)) : a = c ∧ b = e := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hij | hji
  · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hij
    rw [hz] at h₂
    have he : (z+1) * b.val = (z+1) * e.val := by
      nlinarith [congrArg (fun x => i.val * x) h₁]
    have hb := Nat.mul_left_cancel (Nat.succ_pos z) he
    exact ⟨Fin.ext (by omega), Fin.ext hb⟩
  · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hji
    rw [hz] at h₂
    have he : (z+1) * a.val = (z+1) * c.val := by
      nlinarith [congrArg (fun x => j.val * x) h₁]
    have ha := Nat.mul_left_cancel (Nat.succ_pos z) he
    exact ⟨Fin.ext ha, Fin.ext (by omega)⟩

private theorem labelCount62 {B n : ℕ} (g h : Fin B × Fin B → ZMod n)
    (hh : Function.Injective h) :
    (∑ x, ∑ y, if g x = h y then (1 : ℝ) else 0) ≤ (B : ℝ)^2 := by
  calc
    _ ≤ ∑ _x : Fin B × Fin B, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hc : ∃ y, g x = h y
      · obtain ⟨y, hy⟩ := hc
        rw [Finset.sum_eq_single y]
        · exact (ite_eq_left hy).le
        · exact fun z _ hzy => ite_eq_right fun he => hzy (hh (he.symm.trans hy))
        · simp
      · have hc' : ∀ y, g x ≠ h y := not_exists.mp hc
        simp [hc']
    _ = _ := by simp [sq]

private theorem labels62 (d B : ℕ) (hb : 0 < B) :
    ∃ k : ℕ, ∃ φ : Fin d → Fin B → ZMod (k+1),
    (∀ i j k l : Fin d, i ≠ j ∨ k ≠ l ∨ i ≠ k → E62 φ i j k l ≤ (B:ℝ)^2) ∧
    (∀ (i : Fin d) (a b c e : Fin B),
      φ i a + φ i b = φ i c + φ i e ↔ a.val + b.val = c.val + e.val) := by
  classical
  let K := 2 * B
  let N := 2 * (B + K * (d * B))
  let A : Fin d → Fin B → ℕ := fun i a => a.val + K * (i.val * (a.val + 1))
  let φ : Fin d → Fin B → ZMod (N+1) := fun i a => A i a
  have hK : 0 < K := Nat.mul_pos (by decide) hb
  have hA (i : Fin d) (a : Fin B) : A i a ≤ B + K * (d * B) :=
    Nat.add_le_add a.isLt.le (Nat.mul_le_mul_left K (Nat.mul_le_mul i.isLt.le a.isLt))
  have hN (i j : Fin d) (a b : Fin B) : A i a + A j b < N+1 := by
    unfold N
    have := Nat.add_le_add (hA i a) (hA j b)
    omega
  have hφ (i j k l : Fin d) (a b c e : Fin B) :
      φ i a + φ j b = φ k c + φ l e ↔
      a.val + b.val = c.val + e.val ∧
      i.val * (a.val + 1) + j.val * (b.val + 1) =
      k.val * (c.val + 1) + l.val * (e.val + 1) := by
    unfold φ
    rw [← Nat.cast_add, ← Nat.cast_add]
    have aux (i j : Fin d) (a b : Fin B) :
        A i a + A j b = a.val + b.val + K * (i.val * (a.val + 1) + j.val * (b.val + 1)) := by
      unfold A
      ring
    constructor
    · intro hv
      have hn := congrArg ZMod.val hv
      rw [ZMod.val_natCast_of_lt (hN i j a b), ZMod.val_natCast_of_lt (hN k l c e),
        aux, aux] at hn
      have hm := congrArg (fun x : ℕ => x % K) hn
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (show a.val + b.val < K by unfold K; omega),
        Nat.mod_eq_of_lt (show c.val + e.val < K by unfold K; omega)] at hm
      rw [hm] at hn
      exact ⟨hm, Nat.mul_left_cancel hK (Nat.add_left_cancel hn)⟩
    · rintro ⟨ha, hb'⟩
      rw [aux, aux, ha, hb']
  have hdiag (i k : Fin d) (a b c e : Fin B) :
      φ i a + φ i b = φ k c + φ k e ↔ a.val + b.val = c.val + e.val ∧ i = k := by
    rw [hφ, ← Nat.mul_add, ← Nat.mul_add]
    constructor
    · rintro ⟨hs, hv⟩
      rw [show a.val + 1 + (b.val + 1) = c.val + 1 + (e.val + 1) by omega] at hv
      exact ⟨hs, Fin.ext (Nat.mul_right_cancel (by omega) hv)⟩
    · rintro ⟨hs, rfl⟩
      exact ⟨hs, congrArg (fun x => i.val * x) (by omega)⟩
  let g : Fin d → Fin d → Fin B × Fin B → ZMod (N+1) :=
    fun i j x => φ i x.1 + φ j x.2
  have hg (i j : Fin d) (hij : i ≠ j) : Function.Injective (g i j) := by
    rintro ⟨a,b⟩ ⟨c,e⟩ he
    obtain ⟨h₁,h₂⟩ := (hφ i j i j a b c e).mp he
    obtain ⟨rfl,rfl⟩ := labelInject62 hij a b c e h₁ h₂
    rfl
  refine ⟨N, φ, ?_, ?_⟩
  · intro i j k l hx
    have hE : E62 φ i j k l = ∑ x, ∑ y, if g i j x = g k l y then (1:ℝ) else 0 := by
      simp only [E62, Fintype.sum_prod_type, g]
    rw [hE]
    by_cases hkl : k = l
    · subst l
      by_cases hij : i = j
      · subst j
        have hik : i ≠ k := by simpa using hx
        simp [g, hdiag, hik]
      · rw [Finset.sum_comm]
        refine le_trans (le_of_eq ?_) (labelCount62 (g k k) (g i j) (hg i j hij))
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [eq_comm]
    · exact labelCount62 (g i j) (g k l) (hg k l hkl)
  · intro i a b c e
    simpa using hdiag i i a b c e

private theorem approx62 {m d : ℕ} [NeZero m]
    (E : Fin d → Fin d → Fin d → Fin d → ℝ) (c w : Fin d → ℝ)
    (f : Fin d → ZMod m → ℝ) (H M L ε : ℝ)
    (he : ∀ i j k l, 0 ≤ E i j k l) (hd : ∀ i, E i i i i = H)
    (hx : ∀ i j k l, i ≠ j ∨ k ≠ l ∨ i ≠ k → E i j k l ≤ M)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hw : ∀ i, c i ^ 4 = L^4 * w i)
    (hws : (∑ i, w i) = 1)
    (hf : ∀ i x, 0 ≤ f i x) (hfs : ∀ i, ∑ x, f i x = 1)
    (hH : 0 < H) (hM : 0 ≤ M) (hL : 0 < L) (hε : 0 < ε)
    (hsmall : (d:ℝ)^4 * M < ε * H) :
    let F := G62 E c f
    let Z := ∑ t, F t
    0 < Z ∧ (∑ t, |F t / Z - ∑ i, w i * C62 f i i t|) / 2 < ε := by
  classical
  intro F Z
  have hC (i j : Fin d) (t) : 0 ≤ C62 f i j t :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hf _ _) (hf _ _)
  have hC1 (i j : Fin d) : ∑ t, C62 f i j t = 1 := by
    unfold C62
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (hfs j)
    refine Finset.sum_congr rfl fun x _ => ?_
    have hshift : ∑ t, f i (x+t) = 1 := (Equiv.sum_comp (Equiv.addLeft x) (f i)).trans (hfs i)
    rw [← Finset.sum_mul,hshift,one_mul]
  let S := H * L^4
  let Y := fun t => ∑ i, w i * C62 f i i t
  let U := fun i j k l => E i j k l * (c i * c j * c k * c l)
  have hS : 0 < S := mul_pos hH (pow_pos hL _)
  have hY (t) : 0 ≤ Y t := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hC i i t)
    apply nonneg_of_mul_nonneg_right _ (pow_pos hL 4)
    rw [← hw]
    exact pow_nonneg (hc i).1 _
  have hY1 : ∑ t, Y t = 1 := by
    unfold Y
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hC1,mul_one,hws]
  have hU (i j k l : Fin d) : 0 ≤ U i j k l :=
    mul_nonneg (he i j k l) (mul_nonneg
      (mul_nonneg (mul_nonneg (hc i).1 (hc j).1) (hc k).1) (hc l).1)
  have hD (i : Fin d) : U i i i i = S * w i := by
    dsimp only [U,S]
    rw [hd,show c i*c i*c i*c i=c i^4 by ring,hw]
    ring
  let V := fun i j k l : Fin d => if l=i then if k=i then if j=i then S*w i else 0 else 0 else 0
  have hUV (i j k l : Fin d) : V i j k l ≤ U i j k l ∧ U i j k l ≤ V i j k l + M * L^4 := by
    by_cases h : j=i ∧ k=i ∧ l=i
    · obtain ⟨rfl,rfl,rfl⟩ := h
      simp only [V,ite_eq_left rfl,hD]
      exact ⟨le_rfl,le_add_of_nonneg_right (mul_nonneg hM (pow_nonneg hL.le _))⟩
    have hx' : i ≠ j ∨ k ≠ l ∨ i ≠ k := by
      by_cases e : i = j
      · by_cases e' : k = l
        · exact Or.inr (Or.inr (fun a => h ⟨e.symm,a.symm,e'.symm.trans a.symm⟩))
        exact Or.inr (Or.inl e')
      exact Or.inl e
    have hv : V i j k l = 0 := by
      dsimp only [V]
      split_ifs <;> first | rfl | exact False.elim (h (by exact ⟨by assumption,by assumption,by assumption⟩))
    rw [hv,zero_add]
    refine ⟨hU _ _ _ _,mul_le_mul (hx _ _ _ _ hx') ?_
      (mul_nonneg (mul_nonneg (mul_nonneg (hc i).1 (hc j).1) (hc k).1) (hc l).1) hM⟩
    rw [show L^4=L*L*L*L by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hc i).2 (hc j).2 (hc j).1 hL.le)
      (hc k).2 (hc k).1 (mul_nonneg hL.le hL.le))
      (hc l).2 (hc l).1 (by positivity)
  have hFY (t) : S * Y t ≤ F t := by
    have hh : (∑ i, ∑ j, ∑ k, ∑ l, V i j k l * C62 f i k t) ≤ F t :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_right (hUV i j k l).1 (hC i k t)
    have hdiag : S * Y t = (∑ i, ∑ j, ∑ k, ∑ l, V i j k l * C62 f i k t) := by
      simp [V,Y,ite_mul,Finset.mul_sum,mul_assoc]
    exact hdiag.trans_le hh
  have hSZ : S ≤ Z := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hFY t)
    rw [← Finset.mul_sum,hY1,mul_one] at hh
    exact hh
  have hZ : 0 < Z := hS.trans_le hSZ
  have hz : Z = ∑ i, ∑ j, ∑ k, ∑ l, U i j k l := by
    dsimp only [Z,F,G62]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum,hC1,mul_one]
  have hz' : Z ≤ S + (d:ℝ)^4 * M * L^4 := by
    rw [hz]
    calc
      _ ≤ (∑ i, ∑ j, ∑ k, ∑ l, (V i j k l + M*L^4)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => (hUV i j k l).2
      _ = _ := by
        simp [V,Finset.sum_add_distrib,← Finset.mul_sum,hws,nsmul_eq_mul]
        ring
  refine ⟨hZ,?_⟩
  have hpoint (t) : |F t / Z - Y t| ≤ F t / Z + Y t - 2 * (S * Y t / Z) := by
    have h1 := div_le_div_of_nonneg_right (hFY t) hZ.le
    have h2 : S * Y t / Z ≤ Y t :=
      (div_le_iff₀ hZ).mpr ((mul_le_mul_of_nonneg_right hSZ (hY t)).trans_eq (mul_comm _ _))
    exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hpoint t)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,hY1,mul_one] at hh
  have hdiff : Z - S < ε * Z := by
    have hlt := mul_lt_mul_of_pos_right hsmall (pow_pos hL 4)
    rw [mul_assoc ε H] at hlt
    exact lt_of_le_of_lt (sub_le_iff_le_add.mpr (by linarith only [hz']))
      (hlt.trans_le (mul_le_mul_of_nonneg_left hSZ hε.le))
  have hnorm : (∑ t, F t) * Z⁻¹ = 1 := mul_inv_cancel₀ hZ.ne'
  rw [hnorm] at hh
  have hdiff' := (div_lt_iff₀ hZ).mpr hdiff
  rw [sub_div,div_self hZ.ne',div_eq_mul_inv] at hdiff'
  change (∑ t, |F t * Z⁻¹ - Y t|) / 2 < ε
  linarith only [hh,hdiff']

private theorem weigh62 {m d B n : ℕ} [NeZero m] [NeZero n]
    (φ : Fin d → Fin B → ZMod n) (c : Fin d → ℝ) (f : Fin d → ZMod m → ℝ)
    (g : ZMod n × ZMod m → ℝ) :
    (∑ a, P62 φ c f a * g a) = ∑ i, ∑ b, ∑ x, c i * f i x * g (φ i b,x) := by
  simp only [P62, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

private noncomputable def eval62 {α : Type} [Fintype α]
    (p g : α → ℝ) : ℝ := ∑ a, p a * g a

private theorem evalSum62 {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (g : α → β → ℝ) :
    eval62 p (fun a => ∑ i, g a i) = ∑ i, eval62 p (fun a => g a i) := by
  simp only [eval62, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem evalOne62 {B : ℕ} (g : Fin B → ℝ) :
    eval62 (fun _ => 1) g = ∑ b, g b := by
  simp [eval62]

private theorem evalP62 {m d B n : ℕ} [NeZero m] [NeZero n]
    (φ : Fin d → Fin B → ZMod n) (c : Fin d → ℝ) (f : Fin d → ZMod m → ℝ)
    (g : ZMod n × ZMod m → ℝ) :
    eval62 (P62 φ c f) g = ∑ i, eval62 (fun _ => 1)
      (fun b => eval62 (fun x => c i * f i x) (fun x => g (φ i b, x))) := by
  simp only [evalOne62]
  exact weigh62 φ c f g

private theorem evalF62 {m n : ℕ} [NeZero m] [NeZero n]
    (p : ZMod n × ZMod m → ℝ) (t : ZMod m) :
    F62 p t = eval62 p (fun a => eval62 p (fun b => eval62 p (fun c => eval62 p
      (fun d => if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then 1 else 0)))) := by
  simp only [F62, eval62, Finset.mul_sum, mul_ite, mul_one, mul_zero, mul_assoc]

private theorem evalK62 {m d : ℕ} [NeZero m]
    (c : Fin d → ℝ) (f : Fin d → ZMod m → ℝ) (hf : ∀ i, ∑ x, f i x = 1)
    (t : ZMod m) (i j k l : Fin d) (A : Prop) [Decidable A] :
    eval62 (fun x => c i * f i x) (fun x =>
      eval62 (fun y => c j * f j y) (fun _ =>
        eval62 (fun z => c k * f k z) (fun z =>
          eval62 (fun w => c l * f l w) (fun _ =>
            if A ∧ x - z = t then 1 else 0)))) =
      (if A then 1 else 0) * (c i * c j * c k * c l) * C62 f i k t := by
  by_cases ha : A
  · simp only [eval62, ha, true_and, ite_true, one_mul, ← Finset.sum_mul, ← Finset.mul_sum, hf, mul_one]
    simp only [C62, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    simp only [sub_eq_iff_eq_add, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, add_comm t z]
    ring
  · simp [ha, eval62]

private theorem lift62 {m d B n : ℕ} [NeZero m] [NeZero n]
    (φ : Fin d → Fin B → ZMod n) (c : Fin d → ℝ) (f : Fin d → ZMod m → ℝ)
    (hf : ∀ i, ∑ x, f i x = 1) (t : ZMod m) :
    F62 (P62 φ c f) t = G62 (E62 φ) c f t := by
  rw [evalF62]
  simp only [evalP62]
  simp only [evalSum62]
  simp only [evalOne62]
  simp only [evalSum62, G62, E62, Finset.sum_mul]
  repeat' first | apply Finset.sum_congr rfl | intro
  apply evalK62 c f hf

theorem Conjectures.Collatz.FourthClockRealisation : (by
  classical
  exact (∀ (m : ℕ) [NeZero m] (d : ℕ) (w : Fin d → ℝ) (f : Fin d → ZMod m → ℝ),
 (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i x, 0 ≤ f i x) → (∀ i, ∑ x, f i x = 1) →
 ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, let n := k + 1; ∃ p : ZMod n × ZMod m → ℝ,
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
    (let F : ZMod m → ℝ := fun t =>
      ∑ a : ZMod n × ZMod m, ∑ b : ZMod n × ZMod m, ∑ c : ZMod n × ZMod m, ∑ d : ZMod n × ZMod m,
        if a.1 + b.1 = c.1 + d.1 ∧ a.2 - c.2 = t then p a * p b * p c * p d else 0; let Z := ∑ t, F t; 0 < Z ∧ (∑ t, |F t / Z - ∑ i, w i * ∑ x, f i (x+t) * f i x|) / 2 < ε))) := by
  classical
  intro m _ d w f hw hs hf hfs ε he
  obtain ⟨B,hb,hH,hsmall⟩ := sizes62 d ε he
  obtain ⟨k,φ,hcross,hsame⟩ := labels62 d B hb
  obtain ⟨L,hL,c,hc,hpow,hcs⟩ := roots62 w hw hs B hb
  refine ⟨k,P62 φ c f,?_,?_,?_⟩
  · intro x
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => by
      split
      · exact mul_nonneg (hc i).1 (hf i x.2)
      · exact le_rfl
  · have e := weigh62 φ c f (fun _ => 1)
    simp only [mul_one,← Finset.mul_sum,hfs] at e
    rw [e]
    simpa [← Finset.mul_sum] using hcs
  · have hen (i j u v) : 0 ≤ E62 φ i j u v := by
      unfold E62
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun e _ => by split <;> norm_num
    have hd (i) : E62 φ i i i i = H62 B := by
      unfold E62 H62
      simp_rw [hsame i]
    have e := approx62 (E62 φ) c w f (H62 B) ((B:ℝ)^2) L ε hen hd hcross hc hpow hs
      hf hfs hH (sq_nonneg _) hL he hsmall
    have ht : F62 (P62 φ c f) = G62 (E62 φ) c f := funext (lift62 φ c f hfs)
    rw [← ht] at e
    exact e
