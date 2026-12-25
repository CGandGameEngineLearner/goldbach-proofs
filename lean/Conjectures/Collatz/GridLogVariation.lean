import Mathlib

open Real Finset

namespace LogCells

/-- A fixed right slope on a possibly short interval. -/
private def Slope (g : ℝ → ℝ) (x r : ℝ) : Prop :=
  ∃ b, x < b ∧ ∀ y, x ≤ y → y < b → g y - g x = (y-x)*r

private lemma Slope.sub {g f : ℝ → ℝ} {x r s : ℝ} (a : Slope g x r) (b : Slope f x s) :
    Slope (fun t => g t - f t) x (r-s) := by
  obtain ⟨u,hu,p⟩ := a
  obtain ⟨v,hv,q⟩ := b
  refine ⟨min u v,lt_min hu hv,fun y hy h => ?_⟩
  rw [sub_sub_sub_comm,p y hy (lt_min_iff.mp h).1,q y hy (lt_min_iff.mp h).2,mul_sub]

private lemma Slope.shift {g : ℝ → ℝ} {x a r : ℝ} (p : Slope g (x+a) r) :
    Slope (fun t => g (t+a)) x r := by
  obtain ⟨u,hu,h⟩ := p
  refine ⟨u-a,by linarith,fun y hy h' => ?_⟩
  rw [h _ (by linarith) (by linarith)]
  ring

/-- Compare arbitrary increments from right-hand data, including at breakpoints. -/
private lemma control {g M : ℝ → ℝ} (cg : Continuous g) (cm : Continuous M)
    (loc : ∀ z, ∃ r s, Slope g z r ∧ Slope M z s ∧ |r| ≤ s)
    {x y : ℝ} (xy : x ≤ y) : |g y - g x| ≤ M y - M x := by
  let A := {z | |g z - g x| ≤ M z - M x}
  have ca : IsClosed A := isClosed_le ((cg.sub continuous_const).abs) (cm.sub continuous_const)
  apply (ca.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt (by simp [A]) xy
  rintro z ⟨good,_,zy⟩
  obtain ⟨r,s,⟨u,hu,h⟩,⟨v,hv,k⟩,le⟩ := loc z
  obtain ⟨w,zw,b⟩ := exists_between (lt_min zy (lt_min hu hv))
  obtain ⟨wy,b⟩ := lt_min_iff.mp b
  refine ⟨w,?_,zw,wy.le⟩
  change |g z - g x| ≤ M z - M x at good
  have a : |g w - g z| ≤ M w - M z := by
    rw [h _ zw.le (lt_min_iff.mp b).1,k _ zw.le (lt_min_iff.mp b).2,abs_mul,
      abs_of_pos (sub_pos.mpr zw)]
    exact mul_le_mul_of_nonneg_left le (sub_nonneg.mpr zw.le)
  change |g w - g x| ≤ M w - M x
  linarith only [a,good,abs_sub_le (g w) (g z) (g x)]

private noncomputable def tick (U n : ℕ) := log ((n:ℝ)/U) / log 2

private noncomputable def prim (U : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ Ico U (2*U), f n * (min x (tick U (n+1)) - min x (tick U n))

private noncomputable def osc (U : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  prim U f (Int.fract x) - Int.fract x * prim U f 1

private noncomputable def lift (U : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  osc U f x + x * prim U f 1

variable {U : ℕ}

private lemma tick_le (p : 0 < U) {m n : ℕ} (a : U ≤ m) (b : m ≤ n) :
    tick U m ≤ tick U n := by
  have : 0 < m := p.trans_le a
  unfold tick
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (by gcongr)) (Real.log_nonneg (by norm_num))

private lemma tick0 (p : 0 < U) : tick U U = 0 := by simp [tick,div_self (by positivity : (U:ℝ) ≠ 0)]
private lemma tick1 (p : 0 < U) : tick U (2*U) = 1 := by
  have a : (U:ℝ) ≠ 0 := by positivity
  have b : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  simp [tick,mul_div_cancel_right₀ _ a,b]

private lemma prim0 (p : 0 < U) (f : ℕ → ℝ) : prim U f 0 = 0 := by
  apply sum_eq_zero
  intro n hn
  have a := (mem_Ico.mp hn).1
  have b (m : ℕ) (h : U ≤ m) : 0 ≤ tick U m := (tick0 p).symm.le.trans (tick_le p le_rfl h)
  rw [min_eq_left (b n a),min_eq_left (b (n+1) (by omega)),sub_self,mul_zero]

private lemma cont (p : 0 < U) (f : ℕ → ℝ) : Continuous (osc U f) := by
  have c : Continuous (prim U f) := by unfold prim; fun_prop
  have e : Continuous (fun x => prim U f x - x*prim U f 1) := by fun_prop
  apply e.continuousOn.comp_fract''
  simp [prim0 p]

private lemma contLift (p : 0 < U) (f : ℕ → ℝ) : Continuous (lift U f) :=
  (cont p f).add (continuous_id.mul continuous_const)

private lemma period (U : ℕ) (f : ℕ → ℝ) (x : ℝ) : lift U f (x+1) = lift U f x + prim U f 1 := by
  simp only [lift,osc,Int.fract_add_one]
  ring

private noncomputable def coord (U : ℕ) (x : ℝ) :=
  (U:ℝ)*exp (Int.fract x * log 2)
private noncomputable def idx (U : ℕ) (x : ℝ) := ⌊coord U x⌋₊

private lemma inside (p : 0 < U) (x : ℝ) :
    idx U x ∈ Ico U (2*U) ∧ tick U (idx U x) ≤ Int.fract x ∧ Int.fract x < tick U (idx U x + 1) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have a : (U:ℝ) ≤ coord U x := le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (mul_nonneg (Int.fract_nonneg x) h.le))
  have b : coord U x < 2* (U:ℝ) := by
    unfold coord
    rw [mul_comm]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mp (mul_lt_of_lt_one_left h (Int.fract_lt_one x))
  have i := Nat.le_floor a
  have j : idx U x < 2*U := (Nat.floor_lt (by unfold coord;positivity)).mpr (by push_cast;exact b)
  refine ⟨mem_Ico.mpr ⟨i,j⟩,?_,?_⟩
  · have lo : 0 < idx U x := lt_of_lt_of_le p i
    rw [tick,div_le_iff₀ h,Real.log_le_iff_le_exp (by positivity),div_le_iff₀ (by positivity),mul_comm]
    exact Nat.floor_le (a.trans' (by positivity))
  · rw [tick,lt_div_iff₀ h,Real.lt_log_iff_exp_lt (by positivity),lt_div_iff₀ (by positivity),mul_comm]
    push_cast
    exact Nat.lt_floor_add_one _

private lemma slopes (p : 0 < U) (f : ℕ → ℝ) (x : ℝ) :
    Slope (osc U f) x (f (idx U x) - prim U f 1) ∧ Slope (lift U f) x (f (idx U x)) := by
  let n := idx U x
  obtain ⟨hn,lo,hi⟩ := inside p x
  have en := mem_Ico.mp hn
  have last : tick U (n+1) ≤ 1 := (tick_le p (m:=n+1) (by unfold n;omega)
    (show n+1 ≤ 2*U from en.2)).trans_eq (tick1 p)
  let b := x + (tick U (n+1) - Int.fract x)
  have xb : x < b := lt_add_of_pos_right _ (sub_pos.mpr hi)
  have eq (y : ℝ) (hy : x ≤ y) (yb : y < b) :
      osc U f y - osc U f x = (y-x)*(f n - prim U f 1) := by
    have u : Int.fract x + (y-x) < tick U (n+1) := by unfold b at yb;linarith
    have fy : Int.fract y = Int.fract x + (y-x) := by
      have t := Int.fract_nonneg x
      have e : ⌊y⌋ = ⌊x⌋ := by
        rw [Int.floor_eq_iff]
        unfold Int.fract at u t
        constructor <;> linarith
      rw [Int.fract,Int.fract,e]
      ring
    have g : prim U f (Int.fract y) - prim U f (Int.fract x) = f n * (y-x) := by
      unfold prim
      rw [← sum_sub_distrib,sum_eq_single n]
      · have ax : tick U n ≤ Int.fract x := lo
        rw [min_eq_left (show Int.fract y ≤ tick U (n+1) by linarith),
          min_eq_right (show tick U n ≤ Int.fract y by linarith),
          min_eq_left (show Int.fract x ≤ tick U (n+1) from hi.le),
          min_eq_right ax,fy]
        ring
      · intro i hi' ne
        have h := mem_Ico.mp hi'
        rcases lt_or_gt_of_ne ne with lt|gt
        · have a : tick U (i+1) ≤ Int.fract x := (tick_le p (by omega) lt).trans lo
          have c := (tick_le p h.1 (Nat.le_succ i)).trans a
          rw [min_eq_right (c.trans (by linarith : Int.fract x ≤ Int.fract y)),
            min_eq_right (a.trans (by linarith : Int.fract x ≤ Int.fract y)),
            min_eq_right c,min_eq_right a,sub_self]
        · have a : Int.fract y ≤ tick U i := (by linarith : Int.fract y ≤ tick U (n+1)).trans
            (tick_le p (by unfold n;omega) gt)
          have c := a.trans (tick_le p h.1 (Nat.le_succ i))
          have l : Int.fract x ≤ Int.fract y := by linarith
          rw [min_eq_left a,min_eq_left c,min_eq_left (l.trans a),min_eq_left (l.trans c)]
          ring
      · exact fun h => (h hn).elim
    unfold osc
    rw [sub_sub_sub_comm,g,fy]
    ring
  refine ⟨⟨b,xb,eq⟩,b,xb,?_⟩
  intro y hy yb
  have e := eq y hy yb
  simp only [lift,← show n = idx U x from rfl]
  linarith

private lemma ordinary (r x : ℝ) : Slope (fun t => t*r) x r :=
  ⟨x+1,by linarith,fun _ _ _ => (sub_mul _ _ _).symm⟩

private lemma regular (p : 0 < U) (f : ℕ → ℝ) (b : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    (∀ x, osc U f (x+1) = osc U f x) ∧ ∀ x y, |osc U f x - osc U f y| ≤ |x-y| := by
  have μ : |prim U f 1 - 1/2| ≤ 1/2 := by
    have a := control ((contLift p f).sub (continuous_id.mul (continuous_const (y := (1:ℝ)/2))))
      (continuous_id.mul (continuous_const (y := (1:ℝ)/2)))
      (fun z => ⟨_,_,((slopes p f z).2).sub (ordinary _ z),ordinary _ z,
        abs_le.mpr (by constructor <;> linarith [(b (idx U z)).1,(b (idx U z)).2])⟩)
      (show (0:ℝ) ≤ 1 from zero_le_one)
    simp only [Pi.sub_apply,Pi.mul_apply,id,zero_mul,one_mul,sub_zero] at a
    have e := period U f 0
    rw [zero_add] at e
    rw [e] at a
    convert a using 2; ring
  have cmp {x y : ℝ} (h : x ≤ y) : |osc U f y - osc U f x| ≤ y-x := by
    apply control (M := id) (cont p f) continuous_id _ h
    intro z
    refine ⟨_,1,(slopes p f z).1,?_,?_⟩
    · exact ⟨z+1,by linarith,fun y _ _ => (mul_one (y-z)).symm⟩
    · obtain ⟨a,c⟩ := abs_le.mp μ
      exact abs_le.mpr (by constructor <;> linarith [(b (idx U z)).1,(b (idx U z)).2])
  refine ⟨fun x => by simp [osc,Int.fract_add_one],fun x y => ?_⟩
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact cmp h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact cmp h

private noncomputable def mark (B : Finset ℕ) (i : ℕ) : ℝ := if i ∈ B then 1 else 0

private lemma cost (p : 0 < U) (B : Finset ℕ) : prim U (mark B) 1 ≤ B.card * (2 / (U:ℝ)) := by
  have unit (n : ℕ) (h : n ∈ Ico U (2*U)) :
      min 1 (tick U (n+1)) - min 1 (tick U n) ≤ 2/U := by
    obtain ⟨a,b⟩ := mem_Ico.mp h
    have pn : 0 < (n:ℝ) := by exact_mod_cast p.trans_le a
    have pu : 0 < (U:ℝ) := by positivity
    have u : tick U (n+1) ≤ 1 := (tick_le p (by omega) (show n+1 ≤ 2*U from b)).trans_eq (tick1 p)
    have v := (tick_le p a (Nat.le_succ n)).trans u
    rw [min_eq_right u,min_eq_right v,tick,tick,← sub_div,
        ← log_div (by positivity) (by positivity),div_div_div_cancel_right₀ pu.ne']
    have g : log (((↑(n+1:ℕ):ℝ))/n) ≤ 1/n := by
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans
      push_cast
      exact le_of_eq (by field_simp;ring)
    rw [div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < log 2)]
    apply (g.trans (one_div_le_one_div_of_le pu (by exact_mod_cast a))).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.log_two_gt_d9]) pu.le
  unfold prim mark
  simp_rw [ite_mul,one_mul,zero_mul,← sum_filter]
  apply le_trans (sum_le_sum (s:= (Ico U (2*U)).filter (· ∈ B)) (fun n hn => unit _ (mem_filter.mp hn).1))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun n hn => (mem_filter.mp hn).2))
    (by positivity)

private lemma dominate (p : 0 < U) (B : Finset ℕ) {g : ℝ → ℝ}
    (c : Continuous g)
    (bound : ∀ z, ∃ r, Slope g z r ∧ |r| ≤ mark B (idx U z)) {x y : ℝ} (h : x ≤ y) :
    |g y - g x| ≤ lift U (mark B) y - lift U (mark B) x := by
  apply control c (contLift p _) _ h
  intro z
  obtain ⟨r,rs,rl⟩ := bound z
  exact ⟨r,_,rs,(slopes p _ z).2,rl⟩

private lemma variation (p : 0 < U) (B : Finset ℕ) {g : ℝ → ℝ}
    (c : Continuous g)
    (bound : ∀ z, ∃ r, Slope g z r ∧ |r| ≤ mark B (idx U z))
    (m : ℕ) (x : ℕ → ℝ) (inc : ∀ i, i < m → x i ≤ x (i+1)) (span : x m ≤ x 0+1) :
    ∑ i ∈ range m, |g (x (i+1))-g (x i)| ≤ B.card * (2/(U:ℝ)) := by
  have beyond := dominate p B c bound span
  rw [period] at beyond
  have a := sum_le_sum (s:= range m) (fun i hi => dominate p B c bound (inc i (mem_range.mp hi)))
  rw [sum_range_sub (fun i => lift U (mark B) (x i))] at a
  linarith only [a,beyond,cost p B,abs_nonneg (g (x 0+1)-g (x m))]

private lemma cell (p : 0 < U) (x : ℝ) :
    (idx U x:ℝ) ≤ coord U x ∧ coord U x < idx U x + (1:ℝ) :=
  ⟨Nat.floor_le (by unfold coord;positivity),Nat.lt_floor_add_one _⟩

private lemma twice (p : 0 < U) (x : ℝ) :
    idx (2*U) x = 2 * idx U x ∨ idx (2*U) x = 2 * idx U x + 1 := by
  have e : coord (2*U) x = 2*coord U x := by simp [coord,mul_assoc]
  obtain ⟨a,b⟩ := cell p x
  obtain ⟨c,d⟩ := cell (by omega : 0 < 2*U) x
  have u : 2*idx U x < idx (2*U) x + 1 := by
    exact_mod_cast (show 2*(idx U x:ℝ) < idx (2*U) x + (1:ℝ) by linarith)
  have v : idx (2*U) x < 2*idx U x + 2 := by
    exact_mod_cast (show (idx (2*U) x:ℝ) < 2*idx U x + (2:ℝ) by linarith)
  omega

private noncomputable def angle := log 3 / log 2

private lemma rotate (p : 0 < U) (x : ℝ) :
    ∃ r : ℕ, (r = 2 ∨ r = 4) ∧ 3*idx U x ≤ r * idx U (x+angle) + 3 ∧
      r * idx U (x+angle) ≤ 3*idx U x + 2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have l : 1 < angle := (one_lt_div h).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  have u : angle < 2 := by
    rw [angle,div_lt_iff₀ h,show (2:ℝ)*log 2 = log (2^2) by rw [log_pow];norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let k := ⌊Int.fract x + angle⌋
  have fl := Int.floor_le (Int.fract x + angle)
  have a : (1:ℤ) ≤ k := by
    unfold k
    apply Int.le_floor.mpr
    push_cast
    linarith [Int.fract_nonneg x]
  have b : k < 3 := by
    unfold k
    exact_mod_cast (show (↑⌊Int.fract x + angle⌋:ℝ) < 3 by linarith [Int.fract_lt_one x])
  have e : exp ((k:ℝ)*log 2) * coord U (x+angle) = 3*coord U x := by
    have id : Int.fract (x+angle) = Int.fract x + angle - k := by
      rw [← Int.fract_fract_add];rfl
    unfold coord
    rw [id,mul_left_comm,← exp_add,show (k:ℝ)*log 2 + (Int.fract x + angle - k)*log 2 =
      Int.fract x * log 2 + log 3 by unfold angle;field_simp;ring,
      exp_add,exp_log (by norm_num)]
    ring
  obtain ⟨r,hr,scale⟩ : ∃ r : ℕ, (r = 2 ∨ r = 4) ∧
      (r:ℝ)*coord U (x+angle) = 3*coord U x := by
    rcases (show k = 1 ∨ k = 2 by omega) with s|s
    · exact ⟨2,.inl rfl,by norm_num [s,Real.exp_log] at e ⊢;exact e⟩
    · refine ⟨4,.inr rfl,?_⟩
      rw [s,Int.cast_ofNat,two_mul,exp_add,exp_log (by norm_num)] at e
      norm_num at e ⊢
      exact e
  obtain ⟨s,t⟩ := cell p x
  obtain ⟨c,d⟩ := cell p (x+angle)
  have lo : 3 * idx U x < r * idx U (x+angle) + 4 := by
    have h₁ := mul_lt_mul_of_pos_left d (by rcases hr with H|H <;> norm_num [H] : (0:ℝ)<r)
    have h₂ : (r:ℝ) ≤ 4 := by exact_mod_cast (show r ≤ 4 by omega)
    exact_mod_cast (show 3*(idx U x:ℝ) < (r:ℝ)*idx U (x+angle)+4 by linarith)
  have hi : r * idx U (x+angle) < 3*idx U x + 3 := by
    have h₁ := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) r)
    exact_mod_cast (show (r:ℝ)*idx U (x+angle) < 3*(idx U x:ℝ)+3 by linarith)
  exact ⟨r,hr,by omega,by omega⟩

/-- One edge can obstruct the scale-two match at one index. It can also
obstruct the rotated match at either of two adjacent indices. -/
private def danger (F : Finset ℕ) :=
  F.image (· / 2) ∪ (F.image (· / 3) ∪ F.image (fun j => j/3+1))

private lemma sizeDanger (F : Finset ℕ) : (danger F).card ≤ 3*F.card := by
  unfold danger
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add card_image_le (card_union_le _ _))
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add card_image_le card_image_le) _)
  omega

variable {f : ℕ → ℝ} {F : Finset ℕ}

private lemma constant {n y : ℕ} (hn : n ≤ y) (h : ∀ i, n ≤ i → i < y → f (i+1) = f i) :
    f n = f y := by
  induction y,hn using Nat.le_induction with
  | base => rfl
  | succ y hy ih =>
    rw [h _ hy (Nat.lt_succ_self _)]
    exact ih (fun i a b => h i a (by omega))

private lemma twin (p : 0 < U) (even : ∀ n ≥ U, f (2*n) = f n)
    (jump : ∀ j, U ≤ j → j < 6*U → f (j+1) ≠ f j → j ∈ F)
    (x : ℝ) (out : idx U x ∉ F.image (· / 2)) :
    f (idx (2*U) x) = f (idx U x) := by
  obtain ⟨l,h⟩ := mem_Ico.mp (inside p x).1
  rcases twice p x with a|a
  · rw [a,even _ l]
  · have b : f (2*idx U x+1) = f (2*idx U x) := by
      by_contra ne
      exact out (mem_image.mpr ⟨_,jump _ (by omega) (by omega) ne,by omega⟩)
    rw [a,b,even _ l]

private lemma matchRot (p : 0 < U) (even : ∀ n ≥ U, f (2*n) = f n)
    (odd : ∀ n ≥ U, f (2*n+1) = f (3*n+2))
    (jump : ∀ j, U ≤ j → j < 6*U → f (j+1) ≠ f j → j ∈ F)
    (x : ℝ) (out : idx U x ∉ danger F) :
    f (idx U (x+angle)) = f (idx U x) := by
  let n := idx U x
  let m := idx U (x+angle)
  obtain ⟨l,h⟩ : U ≤ n ∧ n < 2*U := mem_Ico.mp (inside p x).1
  have um : U ≤ m := (mem_Ico.mp (inside p (x+angle)).1).1
  obtain ⟨r,hr,a,b⟩ := rotate p x
  change 3*n ≤ r*m+3 at a
  change r*m ≤ 3*n+2 at b
  have um' : U ≤ r*m := um.trans (Nat.le_mul_of_pos_left _ (by omega))
  have factor : f (r*m) = f m := by
    rcases hr with e|e
    · rw [e,even _ um]
    · rw [e,show 4*m=2*(2*m) by omega,even _ (by omega),even _ um]
  have edge : f (2*n+1) = f (2*n) := by
    by_contra bad
    exact out (mem_union.mpr (.inl (mem_image.mpr ⟨_,jump _ (by omega) (by omega) bad,by
      change 2*n/2 = n;omega⟩)))
  have line : f (r*m) = f (3*n+2) := by
    apply constant b
    intro j lo hi
    by_contra bad
    have hj := jump j (by omega) (by omega) bad
    have e : j/3 = n ∨ j/3+1 = n := by omega
    apply out
    refine mem_union.mpr (.inr (mem_union.mpr ?_))
    exact e.imp (fun h => mem_image.mpr ⟨j,hj,h⟩) (fun h => mem_image.mpr ⟨j,hj,h⟩)
  exact factor.symm.trans (line.trans ((odd n l).symm.trans (edge.trans (even n l))))

private lemma charge (B : Finset ℕ) (i : ℕ) {r s : ℝ}
    (br : 0 ≤ r ∧ r ≤ 1) (bs : 0 ≤ s ∧ s ≤ 1) (ok : i ∉ B → r = s) :
    |r-s| ≤ mark B i := by
  by_cases h : i ∈ B
  · rw [mark,ite_eq_left h,abs_le]
    constructor <;> linarith
  · simp [mark,h,ok h]

/-- Variation and change of mean for any bounded dyadically compatible labels. -/
private lemma estimates (p : 0 < U) (b : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (even : ∀ n ≥ U, f (2*n) = f n) (odd : ∀ n ≥ U, f (2*n+1) = f (3*n+2))
    (jump : ∀ j, U ≤ j → j < 6*U → f (j+1) ≠ f j → j ∈ F) :
    (∀ (m : ℕ) (x : ℕ → ℝ), (∀ i, i < m → x i ≤ x (i+1)) → x m ≤ x 0+1 →
      (∑ i ∈ range m, |(osc U f (x (i+1)+angle) - osc U f (x (i+1))) -
        (osc U f (x i+angle) - osc U f (x i))|) ≤ 6*F.card/(U:ℝ)) ∧
    |prim (2*U) f 1 - prim U f 1| ≤ 2*F.card/(U:ℝ) := by
  constructor
  · intro m x inc span
    have c : Continuous (fun z => osc U f (z+angle) - osc U f z) :=
      ((cont p f).comp (continuous_id.add continuous_const)).sub (cont p f)
    refine (variation p (danger F) c ?_ m x inc span).trans ?_
    · intro z
      refine ⟨_,((slopes p f (z+angle)).1.shift.sub (slopes p f z).1),?_⟩
      rw [sub_sub_sub_cancel_right]
      exact charge _ _ (b _) (b _) (matchRot p even odd jump z)
    · have h : ((danger F).card:ℝ) ≤ 3*F.card := by exact_mod_cast sizeDanger F
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · let A := F.image (· / 2)
    have p2 : 0 < 2*U := by omega
    have c : Continuous (fun z => lift (2*U) f z - lift U f z) :=
      (contLift p2 f).sub (contLift p f)
    have k : ∀ z, ∃ r, Slope (fun z => lift (2*U) f z - lift U f z) z r ∧
        |r| ≤ mark A (idx U z) := fun z =>
      ⟨_,(slopes p2 f z).2.sub (slopes p f z).2,
        charge _ _ (b _) (b _) (twin p even jump z)⟩
    have h := dominate p A c k (show (0:ℝ) ≤ 0+1 by norm_num)
    rw [period,period,period] at h
    have bound := cost p A
    rw [← mul_div_assoc] at bound
    have a : (A.card:ℝ) ≤ F.card := by exact_mod_cast (show A.card ≤ F.card from card_image_le)
    calc
      _ ≤ prim U (mark A) 1 := by
        rw [show lift (2*U) f 0 + prim (2*U) f 1 - (lift U f 0 + prim U f 1) -
          (lift (2*U) f 0 - lift U f 0) = prim (2*U) f 1 - prim U f 1 by ring] at h
        linarith
      _ ≤ _ := bound.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end LogCells

theorem Conjectures.Collatz.GridLogVariation : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let f : ℕ → ℕ → ℝ := fun t n => if R n t then 1 else 0; let V : ℕ → ℕ → ℕ := fun t U => cnt (5 * U) (fun i => f t (U + i + 1) ≠ f t (U + i)); let b : ℕ → ℕ → ℝ := fun U n => Real.log ((n : ℝ) / U) / Real.log 2; let G : ℕ → ℕ → ℝ → ℝ := fun t U x => ∑ n ∈ Finset.Ico U (2 * U), f t n * (min x (b U (n + 1)) - min x (b U n)); let H : ℕ → ℕ → ℝ → ℝ := fun t U x => G t U (Int.fract x) - Int.fract x * G t U 1; let a : ℝ := Real.log 3 / Real.log 2; let BV : (ℝ → ℝ) → ℝ → Prop := fun g d => ∀ m : ℕ, ∀ x : ℕ → ℝ, (∀ i : ℕ, i < m → x i ≤ x (i + 1)) → x m ≤ x 0 + 1 → (∑ i ∈ Finset.range m, |g (x (i + 1)) - g (x i)|) ≤ d; let Reg : (ℝ → ℝ) → Prop := fun H => (∀ x : ℝ, H (x + 1) = H x) ∧ ∀ x y : ℝ, |H x - H y| ≤ |x - y|; let D : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun a H x => H (x + a) - H x; ∀ t U : ℕ, 0 < t → t < U → Reg (H t U) ∧ BV (D a (H t U)) (6 * (V t U : ℝ) / U) ∧ |G t (2 * U) 1 - G t U 1| ≤ 2 * (V t U : ℝ) / U)) := by
  classical
  intro T Tn cnt R f V b G H a BV Reg D t U _ ht
  have p : 0 < U := by omega
  let J := (Finset.range (5*U)).filter (fun i => f t (U+i+1) ≠ f t (U+i))
  let F := J.image (U+·)
  have size : V t U = F.card := by
    unfold F
    rw [Finset.card_image_of_injective J (show Function.Injective (U+·) from
      fun _ _ => Nat.add_left_cancel)]
    unfold V cnt J
    apply congrArg Finset.card
    congr 1
  have jump (j : ℕ) (lo : U ≤ j) (hi : j < 6*U) (ne : f t (j+1) ≠ f t j) : j ∈ F := by
    refine Finset.mem_image.mpr ⟨j-U,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,
      Nat.add_sub_of_le lo⟩
    rwa [Nat.add_sub_of_le lo]
  have binary (n : ℕ) : 0 ≤ f t n ∧ f t n ≤ 1 := by unfold f;split <;> norm_num
  have shift (k x : ℕ) : Tn (k+1) x = Tn k (T x) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg T ih
  have next (x : ℕ) (hx : t < x) : f t x = f t (T x) := by
    have e : R x t ↔ R (T x) t := by
      constructor
      · rintro ⟨_|k,h⟩
        · change x = t at h;omega
        · exact ⟨k,(shift k x).symm.trans h⟩
      · rintro ⟨k,h⟩
        exact ⟨k+1,(shift k x).trans h⟩
    simp only [f,e]
  have even (n : ℕ) (h : U ≤ n) : f t (2*n) = f t n := by
    rw [next (2*n) (by omega),show T (2*n) = n by unfold T;split <;> omega]
  have odd (n : ℕ) (h : U ≤ n) : f t (2*n+1) = f t (3*n+2) := by
    rw [next (2*n+1) (by omega),show T (2*n+1) = 3*n+2 by unfold T;split <;> omega]
  rw [size]
  exact ⟨LogCells.regular p _ binary,LogCells.estimates p binary even odd jump⟩
