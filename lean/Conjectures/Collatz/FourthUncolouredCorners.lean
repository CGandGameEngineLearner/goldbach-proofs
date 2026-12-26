import Conjectures.Collatz.CensusSparseCutoff

private def val102 (A : Finset ℕ) : ℕ :=
  ∑ i ∈ A, 2^i * 3^(A.filter fun j => i < j).card
private def wt102 (A : Finset ℕ) : ℕ := ∑ i ∈ A, i
private def C102 (d m : ℕ) (w : ℕ → ℕ) :=
  ∑ A ∈ (Finset.range m).powersetCard d, w (val102 A)
private def R102 (d m : ℕ) (w : ℕ → ℕ) :=
  ∑ A ∈ (Finset.range m).powersetCard d, w (val102 A) * wt102 A
private def Exp102 (d c : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ a : ℕ → ℕ, a d = c ∧ ∀ t : ℕ, f t = ∑ i ∈ Finset.range (d+1), a i * Nat.choose t i

private theorem insert102 (A : Finset ℕ) (m : ℕ) (ha : ∀ i ∈ A, i < m) :
    val102 (insert m A) = 3 * val102 A + 2^m := by
  have hm : m ∉ A := fun h => (ha m h).false
  have hg : (A.filter fun j => m < j) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun h => (ha j h.1).not_gt h.2
  unfold val102
  rw [Finset.sum_insert hm,add_comm,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hm' : m ∉ A.filter (fun j => i < j) := fun h => hm (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, ite_eq_left (ha i hi), Finset.card_insert_of_notMem hm', pow_succ,
      ← mul_assoc, mul_comm _ (3:ℕ)]
  · simp [Finset.filter_insert,hg]

private theorem split102 (m d : ℕ) (f : Finset ℕ → ℕ) :
    (∑ A ∈ (Finset.range (m+1)).powersetCard (d+1), f A) =
      (∑ A ∈ (Finset.range m).powersetCard (d+1), f A) +
      (∑ A ∈ (Finset.range m).powersetCard d, f (insert m A)) := by
  have hm : m ∉ Finset.range m := Finset.notMem_range_self
  have hh : ∀ e : ℕ, ∀ A ∈ (Finset.range m).powersetCard e, m ∉ A :=
    fun _ _ ha h => hm ((Finset.mem_powersetCard.mp ha).1 h)
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert hm, Finset.sum_union, Finset.sum_image]
  · intro A hA B hB he
    have h := congrArg (fun S : Finset ℕ => S.erase m) he
    simpa only [Finset.erase_insert (hh _ _ hA), Finset.erase_insert (hh _ _ hB)] using h
  · apply Finset.disjoint_left.mpr
    intro A hA him
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp him
    exact hh _ _ hA (Finset.mem_insert_self _ _)

private theorem single102 (m d : ℕ) (w : ℕ → ℕ) :
    let v := fun z => w (3*z + 2^m)
    C102 (d+1) (m+1) w = C102 (d+1) m w + C102 d m v ∧
    R102 (d+1) (m+1) w = R102 (d+1) m w + (R102 d m v + m*C102 d m v) := by
  dsimp only
  unfold C102 R102
  rw [split102, split102 m d (fun A => w (val102 A) * wt102 A), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  constructor
  · congr 1
    apply Finset.sum_congr rfl
    intro A hA
    rw [insert102 A m (fun _ hi => Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hi))]
  · congr 1
    apply Finset.sum_congr rfl
    intro A hA
    have ha : ∀ i ∈ A, i < m := fun _ hi =>
      Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 hi)
    unfold wt102
    rw [insert102 A m ha, Finset.sum_insert (fun h => (ha m h).false),
      mul_add, mul_comm _ m, add_comm]

private def q103 (j : ℕ) : ℕ := if j=0 then 1 else 2*3^(j-1)

private def dif103 (V : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ A ∈ V.powerset, (let w := ∑ j ∈ A, q103 j; if w ≤ n then (-1 : ℤ) ^ A.card * (f (n-w) : ℤ) else 0)

private def fin103 (l k : ℕ) (f : ℕ → ℕ) : Prop :=
  let V := Finset.Icc l k
  let N := ∑ j ∈ V, q103 j
  (∀ n : ℕ, 0 ≤ dif103 V f n ∧ (N ≤ n → dif103 V f n = 0)) ∧
  (∑ n ∈ Finset.range N, dif103 V f n) = ((∏ j ∈ Finset.Ico l k, q103 j : ℕ) : ℤ)

private def quasi103 (k d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ a : ℕ → ℕ → ℂ, (∀ i m : ℕ, i ≤ d → a i (m + q103 (k - i)) = a i m) ∧
    (∀ m : ℕ, (f m : ℂ) = ∑ i ∈ Finset.range (d + 1), a i m * (m : ℂ) ^ i)

private def z103 (y i : ℕ) := (2^(i+1)*y-1)/3

private def ok103 (k y i : ℕ) : Prop := 2^(i+1)*y % 3 = 1 ∧ (k=0 ∨ z103 y i % 3 ≠ 0)

private noncomputable def S103 (k y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (q103 (k+1))).filter (ok103 k y)

private def F103 (l B d n y : ℕ) := C102 d n (fun z =>
  if Nat.ModEq (3^(l+d)) (3^d*B+z) (2^n*y) then 1 else 0)

private theorem expSum104 (Q d : ℕ) (L : ℕ → ℕ) (F : ℕ → ℕ → ℕ)
    (h : ∀ i ∈ Finset.range Q, Exp102 d (L i) (F i)) :
    Exp102 d (∑ i ∈ Finset.range Q, L i) (fun t => ∑ i ∈ Finset.range Q, F i t) := by
  classical
  let a (i : ℕ) := if hi : i ∈ Finset.range Q then Classical.choose (h i hi) else fun _ => 0
  have ha (i : ℕ) (hi : i ∈ Finset.range Q) :
      a i d = L i ∧ ∀ t, F i t = ∑ j ∈ Finset.range (d+1), a i j * Nat.choose t j := by
    dsimp only [a]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (h i hi)
  refine ⟨fun j => ∑ i ∈ Finset.range Q, a i j, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i hi => (ha i hi).1
  · intro t
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range (d+1))]
    exact Finset.sum_congr rfl fun i hi => (ha i hi).2 t

private theorem expStep104 (d c : ℕ) (f g : ℕ → ℕ) (hf : Exp102 d c f)
    (hg : ∀ t, g (t+1) = g t + f t) : Exp102 (d+1) c g := by
  obtain ⟨a,ha,he⟩ := hf
  let b (i : ℕ) := if i = 0 then g 0 else a (i-1)
  refine ⟨b, by simp [b,ha], ?_⟩
  intro t
  rw [Finset.sum_range_succ']
  simp only [b, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.choose_zero_right, mul_one,
    ite_true]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hg, ih, he]
    simp only [Nat.choose_succ_succ, mul_add, Finset.sum_add_distrib]
    ac_rfl

private def descend104 (w : ℕ → ℕ) (i z : ℕ) : ℕ := w (3*z+2^i)

private def top104 (Q : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, w => w 0
  | d+1, w => ∑ i ∈ Finset.range Q, top104 Q d (descend104 w i)

private theorem topSum104 (Q d c : ℕ) (f : ℕ → ℕ → ℕ) :
    top104 Q d (fun z => ∑ j ∈ Finset.range c, f j z) =
      ∑ j ∈ Finset.range c, top104 Q d (f j) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp only [top104]
    rw [Finset.sum_comm (s := Finset.range c)]
    apply Finset.sum_congr rfl
    intro i _
    exact ih (fun j => descend104 (f j) i)

private theorem topScale104 (Q d c : ℕ) (w : ℕ → ℕ) :
    top104 Q d (fun z => c*w z) = c * top104 Q d w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    rw [top104, top104, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ih (descend104 w i)

private theorem topConst104 (Q d c : ℕ) :
    top104 Q d (fun _ => c) = c * Q^d := by
  induction d with
  | zero => simp [top104]
  | succ d ih =>
    rw [top104]
    change (∑ _i ∈ Finset.range Q, top104 Q d (fun _ => c)) = _
    simp [ih, pow_succ, Nat.mul_comm, Nat.mul_left_comm]

private theorem topMono104 (Q d : ℕ) (w v : ℕ → ℕ) (h : ∀ z, w z ≤ v z) :
    top104 Q d w ≤ top104 Q d v := by
  induction d generalizing w v with
  | zero => exact h 0
  | succ d ih =>
    rw [top104,top104]
    exact Finset.sum_le_sum fun i _ => ih _ _ fun z => h (3*z+2^i)

private theorem rot104 (Q : ℕ) (w : ℕ → ℕ) (hw : ∀ i, w (i+Q) = w i) (s : ℕ) :
    (∑ i ∈ Finset.range Q, w (s+i)) = ∑ i ∈ Finset.range Q, w i := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := Finset.sum_range_succ' (fun i => w (s+i)) Q
    rw [Finset.sum_range_succ, ih, hw, add_zero] at h
    rw [← ih]
    simp_rw [show ∀ i : ℕ, s+1+i = s+(i+1) by intro; omega]
    rw [ih]
    exact Nat.add_right_cancel h.symm

private theorem power104 (M Q t : ℕ) (hp : Nat.ModEq M (2^Q) 1) :
    Nat.ModEq M (2^(t*Q)) 1 := by
  rw [mul_comm,pow_mul]
  simpa using hp.pow t

private theorem poly104 (M Q d : ℕ) (hp : Nat.ModEq M (2^Q) 1)
    (w : ℕ → ℕ) (hw : ∀ a b, Nat.ModEq M a b → w a = w b) (s : ℕ) :
    Exp102 d (top104 Q d w) (fun t => C102 d (s+t*Q) w) := by
  induction d generalizing w s with
  | zero =>
    refine ⟨fun _ => w 0,rfl,?_⟩
    intro t
    simp [C102, val102, Finset.powersetCard_zero]
  | succ d ih =>
    let F := fun i t => C102 d (s+i+t*Q) (descend104 w (s+i))
    have hF (i : ℕ) (_ : i ∈ Finset.range Q) :
        Exp102 d (top104 Q d (descend104 w (s+i))) (F i) :=
      ih _ (fun a b hab => hw _ _ ((hab.mul_left 3).add_right _)) _
    have hsum := expSum104 Q d (fun i => top104 Q d (descend104 w (s+i))) F hF
    have rot : (∑ i ∈ Finset.range Q, top104 Q d (descend104 w (s+i))) = top104 Q (d+1) w := by
      rw [top104]
      apply rot104 Q (fun i => top104 Q d (descend104 w i)) _ s
      intro i
      apply congrArg (top104 Q d)
      funext z
      apply hw
      rw [pow_add]
      exact Nat.ModEq.add_left _ (by simpa using hp.mul_left (2^i))
    rw [rot] at hsum
    apply expStep104 _ _ _ _ hsum
    intro t
    have aux (r : ℕ) :
        C102 (d+1) (s+t*Q+r) w =
          C102 (d+1) (s+t*Q) w + ∑ i ∈ Finset.range r, F i t := by
      induction r with
      | zero => simp
      | succ r ihr =>
        have hpow : Nat.ModEq M (2^(s+t*Q+r)) (2^(s+r)) := by
          rw [show s+t*Q+r=s+r+t*Q by omega, pow_add]
          simpa using (power104 M Q t hp).mul_left (2^(s+r))
        have he : (fun z => w (3*z+2^(s+t*Q+r))) = descend104 w (s+r) :=
          funext fun z => hw _ _ (hpow.add_left _)
        rw [← Nat.add_assoc, (single102 (s+t*Q+r) d w).1, ihr, he, Finset.sum_range_succ]
        unfold F
        rw [show s+t*Q+r=s+r+t*Q by omega, Nat.add_assoc]
    simpa only [Nat.add_mul,one_mul, ← Nat.add_assoc] using aux Q

private theorem qpos103 (k : ℕ) : 0 < q103 k := by
  unfold q103
  split <;> positivity

private theorem qdvd103 {i j : ℕ} (h : i ≤ j) : q103 i ∣ q103 j := by
  unfold q103
  by_cases hi : i = 0
  · simp [hi]
  rw [ite_eq_right hi,ite_eq_right (show j ≠ 0 by omega)]
  exact mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))

private theorem shiftQuasi103 (k d : ℕ) (f : ℕ → ℕ) (hf : quasi103 k d f) (s : ℕ) :
    quasi103 k d (fun n => f (n+s)) := by
  obtain ⟨a,ha,hf⟩ := hf
  let b := fun (j i n : ℕ) => if j ≤ i then
    a i (n+s) * ((s : ℂ)^(i-j) * (i.choose j : ℂ)) else 0
  refine ⟨fun j n => ∑ i ∈ Finset.range (d+1), b j i n,?_,?_⟩
  · intro j n _
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hji : j ≤ i
    · have hh := Finset.mem_range.mp hi
      have he : ∀ x t : ℕ, a i (x+q103 (k-i)*t) = a i x := by
        intro x t
        induction t with
        | zero => simp
        | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, ha _ _ (by omega), ih]
      obtain ⟨t,ht⟩ := qdvd103 (show k-i ≤ k-j by omega)
      unfold b
      rw [show n+q103 (k-j)+s=n+s+q103 (k-i)*t by rw [ht]; omega, he]
    · simp [b,hji]
  · intro n
    rw [hf]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [add_pow, Finset.mul_sum]
    have hs : Finset.range (i+1) ⊆ Finset.range (d+1) :=
      Finset.range_mono (Finset.mem_range.mp hi)
    have heq : ∀ j ∈ Finset.range (d+1), j ∉ Finset.range (i+1) →
        b j i n * (n : ℂ)^j = 0 := by
      intro j _ hj
      have : ¬j ≤ i := fun h => hj (Finset.mem_range.mpr (by omega))
      simp [b,this]
    rw [← Finset.sum_subset hs heq]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold b
    rw [ite_eq_left hji]
    ac_rfl

private theorem countPow104 (k Q a b : ℕ) (hk : 0 < k) (_hQ : 0 < Q) (hp : Nat.ModEq (3^k) (2^Q) 1) (ha : a % 3=0) (hb : b % 3≠0) :
    (2*3^(k-1)) * (∑ j ∈ Finset.range Q, if Nat.ModEq (3^k) (a + 2^j) b then 1 else 0) = Q := by
  classical
  let C := ∑ j ∈ Finset.range Q, if Nat.ModEq (3^k) (2^j) 1 then (1:ℕ) else 0
  have hc (i : ℕ) : Nat.Coprime (3^k) (2^i) :=
    ((show Nat.Coprime 3 2 by decide).pow_left k).pow_right i
  have uniform (x y : ℕ) (hx : x % 3 = 0) (hy : y % 3 ≠ 0) :
      (∑ j ∈ Finset.range Q, if Nat.ModEq (3^k) (x + 2^j) y then 1 else 0) = C := by
    let f := fun j : ℕ => if Nat.ModEq (3^k) (x + 2^j) y then (1:ℕ) else 0
    obtain ⟨i,_,hi⟩ := LingzeCensus.unitturn ((y:ℤ)-x) (by omega) (k-1)
    rw [Nat.sub_add_cancel hk] at hi
    have hi' : Nat.ModEq (3^k) (x+2^i) y := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      simpa using hi.add_left (x:ℤ)
    have per (j : ℕ) : f (Q+j) = f j := by
      have hm : Nat.ModEq (3^k) (x+2^(Q+j)) (x+2^j) := by
        rw [pow_add]
        simpa using (hp.mul_right (2^j)).add_left x
      have heq : Nat.ModEq (3^k) (x+2^(Q+j)) y ↔ Nat.ModEq (3^k) (x+2^j) y :=
        ⟨fun h => hm.symm.trans h,fun h => hm.trans h⟩
      simp only [f,heq]
    have sh : (∑ j ∈ Finset.range Q, f j) = ∑ j ∈ Finset.range Q, f (i+j) := by
      have h := Finset.sum_range_add f Q i
      rw [Nat.add_comm Q i, Finset.sum_range_add f i Q] at h
      simp_rw [per] at h
      omega
    refine sh.trans (Finset.sum_congr rfl ?_)
    intro j _
    have heq : Nat.ModEq (3^k) (x+2^(i+j)) y ↔ Nat.ModEq (3^k) (2^j) 1 := by
      rw [pow_add]
      constructor
      · intro h
        have u := Nat.ModEq.add_left_cancel' x (h.trans hi'.symm)
        apply Nat.ModEq.cancel_left_of_coprime (hc i)
        simpa using u
      · intro h
        have u : Nat.ModEq (3^k) (x+2^i*2^j) (x+2^i) := by
          simpa using (h.mul_left (2^i)).add_left x
        exact u.trans hi'
    simp only [f,heq]
  let S := (Finset.range (3^k)).filter (fun y => Nat.Coprime (3^k) y)
  have card : S.card = 2*3^(k-1) := by
    change Nat.totient (3^k) = _
    rw [Nat.totient_prime_pow Nat.prime_three hk, Nat.mul_comm]
  have each (y : ℕ) (hy : y ∈ S) :
      (∑ j ∈ Finset.range Q, if Nat.ModEq (3^k) (2^j) y then 1 else 0) = C := by
    have hc' := (Finset.mem_filter.mp hy).2
    rw [Nat.coprime_pow_left_iff hk, Nat.prime_three.coprime_iff_not_dvd] at hc'
    simpa only [zero_add] using uniform 0 y rfl (fun e => hc' (Nat.dvd_of_mod_eq_zero e))
  have once (j : ℕ) : (∑ y ∈ S, if Nat.ModEq (3^k) (2^j) y then (1:ℕ) else 0) = 1 := by
    have hm : 2^j % 3^k ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
      change Nat.gcd _ _ = 1
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact hc j
    rw [Finset.sum_eq_single_of_mem _ hm]
    · exact ite_eq_left (Nat.mod_modEq _ _).symm
    · intro y hy hne
      apply ite_eq_right
      intro h
      apply hne
      exact (Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)).symm.trans h.symm
  rw [uniform a b ha hb,← card]
  calc
    _ = ∑ _ ∈ S, C := by simp
    _ = ∑ y ∈ S, ∑ j ∈ Finset.range Q, if Nat.ModEq (3^k) (2^j) y then (1:ℕ) else 0 :=
      Finset.sum_congr rfl (fun y hy => (each y hy).symm)
    _ = Q := by rw [Finset.sum_comm];simp_rw [once];simp

private theorem orderPow104 (k Q : ℕ) (hk : 0 < k) (hQ : 0 < Q) (hp : Nat.ModEq (3^k) (2^Q) 1) (hu : ∀ j : ℕ, 0 < j → j < Q → ¬ Nat.ModEq (3^k) (2^j) 1) : Q = 2*3^(k-1) := by
  have e := countPow104 k Q 0 1 hk hQ hp rfl (by decide)
  simp only [zero_add] at e
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hQ)] at e
  · simpa [Nat.ModEq] using e.symm
  · intro j hj hj0
    exact ite_eq_right (hu j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj))

private theorem periodPower103 (k : ℕ) : Nat.ModEq (3^k) (2^(q103 k)) 1 := by
  cases k with
  | zero => simpa only [pow_zero] using Nat.modEq_one (a := 2^(q103 0)) (b := 1)
  | succ k =>
    obtain ⟨c,hc⟩ := LingzeCensus.turn k
    simp only [q103, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    apply Int.natCast_modEq_iff.mp
    push_cast
    rw [hc]
    exact Int.add_modulus_mul_modEq_iff.mpr .rfl

private theorem unif103 (k Q y B : ℕ) (hk : 0 < k) (hQ : 0 < Q)
    (hp : Nat.ModEq (3^k) (2^Q) 1) (hy : y % 3 ≠ 0) (hb : B % 3 ≠ 0) :
    q103 k * (∑ i ∈ Finset.range Q, if Nat.ModEq (3^k) (2^i*y) B then 1 else 0) = Q := by
  obtain ⟨j,_,hj⟩ := LingzeCensus.unitturn (y : ℤ) (by omega) (k-1)
  rw [Nat.sub_add_cancel hk] at hj
  have hmod : Nat.ModEq (3^k) (2^j) y := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact hj
  let f := fun i : ℕ => if Nat.ModEq (3^k) (2^i) B then 1 else 0
  have per (i : ℕ) : f (Q+i) = f i := by
    have he : Nat.ModEq (3^k) (2^(Q+i)) (2^i) := by
      rw [pow_add]
      simpa using hp.mul_right (2^i)
    have hh : Nat.ModEq (3^k) (2^(Q+i)) B ↔ Nat.ModEq (3^k) (2^i) B :=
      ⟨fun h => he.symm.trans h, fun h => he.trans h⟩
    simp only [f,hh]
  have he (i : ℕ) : (if Nat.ModEq (3^k) (2^i*y) B then 1 else 0) = f (j+i) := by
    have hh : Nat.ModEq (3^k) (2^i*y) (2^(j+i)) := by
      rw [Nat.add_comm j,pow_add]
      exact hmod.symm.mul_left _
    have hh' : Nat.ModEq (3^k) (2^i*y) B ↔ Nat.ModEq (3^k) (2^(j+i)) B :=
      ⟨fun h => hh.symm.trans h, fun h => hh.trans h⟩
    simp only [f,hh']
  have hr := Finset.sum_range_add f Q j
  rw [Nat.add_comm Q j, Finset.sum_range_add f j Q] at hr
  simp_rw [per] at hr
  have ht : (∑ i ∈ Finset.range Q, f (j+i)) = ∑ i ∈ Finset.range Q, f i := by omega
  simp_rw [he,ht]
  simpa only [q103,ite_eq_right hk.ne',zero_add,f] using countPow104 k Q 0 B hk hQ hp rfl hb

private theorem card103 (k y : ℕ) (hy : y % 3 ≠ 0) : (S103 k y).card = q103 k := by
  classical
  have hy' : (2*y) % 3 ≠ 0 := by omega
  unfold S103
  have eqv : ((Finset.range (q103 (k+1))).filter (ok103 k y)).card =
      ∑ i ∈ Finset.range (q103 (k+1)), if ok103 k y i then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [eqv]
  by_cases hk : k = 0
  · subst k
    have h := unif103 1 2 (2*y) 1 (by decide) (by decide) (by decide) hy' (by decide)
    have he (i : ℕ) : ok103 0 y i ↔ Nat.ModEq (3^1) (2^i*(2*y)) 1 := by
      simp only [ok103,Nat.ModEq,pow_succ,mul_assoc]
      norm_num
    simp_rw [he]
    norm_num [q103] at h ⊢
    omega
  · have hk' : 2 ≤ k+1 := by omega
    have hper : Nat.ModEq (3^2) (2^(q103 (k+1))) 1 :=
      (periodPower103 _).of_dvd (pow_dvd_pow _ hk')
    have h4 := unif103 2 _ (2*y) 4 (by decide) (qpos103 _) hper hy' (by decide)
    have h7 := unif103 2 _ (2*y) 7 (by decide) (qpos103 _) hper hy' (by decide)
    have he (i : ℕ) :
        (if ok103 k y i then (1:ℕ) else 0) =
          (if Nat.ModEq (3^2) (2^i*(2*y)) 4 then 1 else 0) +
          (if Nat.ModEq (3^2) (2^i*(2*y)) 7 then 1 else 0) := by
      have key (a : ℕ) : (if a % 3=1 ∧ (a-1)/3 % 3≠0 then (1:ℕ) else 0) =
          (if Nat.ModEq (3^2) a 4 then 1 else 0)+(if Nat.ModEq (3^2) a 7 then 1 else 0) := by
        split_ifs <;> simp_all only [Nat.ModEq] <;> omega
      simpa only [ok103,z103,pow_succ 2 i,mul_assoc,hk,false_or] using key (2^i*(2*y))
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    have hp : q103 (k+1) = 3*q103 k := by
      simp only [q103,ite_eq_right hk,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      have he : 3^k = 3^(k-1)*3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [he]
      ring
    rw [show q103 2 = 6 by decide] at h4 h7
    omega

open LingzeCensus

private theorem affine104 (m x : ℕ) :
    2^m * U m x = 3^K m x * x + val102 (W m x) := by
  induction m with
  | zero => simp [K, W, val102]
  | succ m ih =>
    have ha (i : ℕ) (hi : i ∈ W m x) : i < m :=
      Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [us, pow_succ, mul_assoc, ws, ks]
    by_cases hp : U m x % 2 = 1
    · have he : 2 * T (U m x) = 3 * U m x + 1 := by
        unfold T
        rw [ite_eq_right (by omega)]
        omega
      rw [ite_eq_left hp, ite_eq_left hp, insert102 _ _ ha, he, pow_succ,
        mul_add, mul_left_comm (2^m) 3, ih]
      ring
    · have he : 2 * T (U m x) = U m x := by
        unfold T
        rw [ite_eq_left (by omega)]
        omega
      rw [ite_eq_right hp, ite_eq_right hp, he, ih]

private theorem ksuf104 (h b m z : ℕ) :
    K (h+m) (b+2^h*z) = K h b + K m (U h (b+2^h*z)) := by
  have hs := shift (h+m) (b+2^h*z) 1
  rw [mul_one, mul_one, show b+2^h*z+2^(h+m) = b+2^h*(z+2^m) by rw [pow_add]; ring,
    LingzeCensus.join, LingzeCensus.join, shift, shift, mul_add, ← add_assoc,
    mul_comm (3^K h b) (2^m), shift] at hs
  rw [shift]
  apply Nat.pow_right_injective (by decide : 2 ≤ 3)
  dsimp only
  rw [pow_add, mul_comm (3^K h b)]
  exact (Nat.add_left_cancel hs).symm

private theorem memI104 (h b m z : ℕ) (hb : b < 2^h) :
    b + 2^h*z ∈ I (h+m) ↔ z ∈ I m := by
  simp only [I, Finset.mem_Ico, Nat.add_assoc h m 1, pow_add (2:ℕ) h]
  have hp : 0 < 2^h := by positivity
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · by_contra! hz
      have := Nat.mul_le_mul_left (2^h) (show z+1 ≤ 2^m by omega)
      rw [mul_add,mul_one] at this
      omega
    · exact Nat.lt_of_mul_lt_mul_left (by omega : 2^h*z < 2^h*2^(m+1))
  · rintro ⟨hl,hu⟩
    have h1 := Nat.mul_le_mul_left (2^h) hl
    have h2 := Nat.mul_le_mul_left (2^h) (show z+1 ≤ 2^(m+1) by omega)
    rw [mul_add,mul_one] at h2
    omega

private theorem inj104 (h b m : ℕ) :
    Set.InjOn (fun z => W m (U h (b+2^h*z))) (I m : Set ℕ) := by
  intro z hz u hu he
  simp only [shift] at he
  let X := fun z => U h b + 3^K h b*z
  have ha := affine104 m (X z)
  have hb := affine104 m (X u)
  change W m (X z) = W m (X u) at he
  unfold K at ha hb
  rw [he] at ha
  have hmod : 2^m * U m (X z) ≡ 2^m * U m (X u) [MOD 2^m] := by
    simp [Nat.ModEq]
  rw [ha,hb] at hmod
  have hmod' := Nat.ModEq.add_right_cancel' _ hmod
  have hxu : X z ≡ X u [MOD 2^m] :=
    Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_pow_primes _ _ Nat.prime_two Nat.prime_three (by decide)) hmod'
  unfold X at hxu
  have hzu : z ≡ u [MOD 2^m] :=
    Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_pow_primes _ _ Nat.prime_two Nat.prime_three (by decide))
      (Nat.ModEq.add_left_cancel' _ hxu)
  obtain ⟨hlz,huz⟩ := Finset.mem_Ico.mp hz
  obtain ⟨hlu,huu⟩ := Finset.mem_Ico.mp hu
  rw [pow_succ] at huz huu
  exact Nat.le_antisymm (hzu.le_of_lt_add (by omega)) (hzu.symm.le_of_lt_add (by omega))

private theorem surj104 (h b m : ℕ) :
    (I m).image (fun z => W m (U h (b+2^h*z))) = (Finset.range m).powerset := by
  apply Finset.eq_of_subset_of_card_le
  · intro A hA
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  rw [Finset.card_image_of_injOn (inj104 h b m)]
  simp [I, pow_succ]
  omega

private theorem residue104 (a s b n x y t c r : ℕ)
    (he : a + n*x = s*t + n*b)
    (hp : n.Coprime s) (hr : r < c) (ht : n < t ∧ t < 2*n) (hy : n < y ∧ y < 2*n) :
    (a + n*r ≡ s*y + n*b [MOD c*n]) ↔ t = y ∧ x % c = r := by
  have hn : n ≠ 0 := by omega
  have ha : (a + n*r ≡ s*t + n*b [MOD c*n]) ↔ x % c = r := by
    rw [← he, Nat.ModEq.add_iff_left (Nat.ModEq.refl a), mul_comm n r, mul_comm n x,
      Nat.ModEq.mul_right_cancel_iff' hn]
    exact ⟨fun h => Nat.mod_eq_of_modEq h.symm hr, fun h => by
      show r % c = x % c
      rw [Nat.mod_eq_of_lt hr,h]⟩
  constructor
  · intro hm
    have hm' := hm.of_mul_left c
    have hd : a + n*x ≡ a + n*r [MOD n] := by simp [Nat.ModEq]
    rw [he] at hd
    have hty : t ≡ y [MOD n] :=
      Nat.ModEq.cancel_left_of_coprime hp (Nat.ModEq.add_right_cancel' _ (hd.trans hm'))
    have eq := Nat.le_antisymm (hty.le_of_lt_add (by omega)) (hty.symm.le_of_lt_add (by omega))
    subst y
    exact ⟨rfl, ha.mp hm⟩
  · rintro ⟨rfl,h⟩
    exact ha.mpr h

private theorem kdetect104 (m x k y : ℕ) (hx : x ∈ I m)
    (hy : 3^k < y ∧ y < 2*3^k) (he : U m x = y) :
    K m x = k := by
  have hband : (K m x = 0 ∧ U m x = 1) ∨
      (0 < K m x ∧ 3^(K m x) < U m x ∧ U m x < 2*3^(K m x) ∧ U m x % 3 ≠ 0) :=
    Conjectures.Collatz.ReturnBand m x hx
  rcases hband with ⟨h0,h1⟩ | ⟨_,hl,hu,_⟩
  · have hp : 0 < 3^k := by positivity
    omega
  · rcases lt_trichotomy (K m x) k with h|h|h
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) h
      rw [pow_succ] at hpow
      omega
    · exact h
    · have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) h
      rw [pow_succ] at hpow
      omega

private theorem weight104 (h b k y m c r z : ℕ)
    (hx : b + 2^h*z ∈ I (h+m)) (hk : K h b < k)
    (hy : 3^k < y ∧ y < 2*3^k) (hr : r < c)
    (hd : K m (U h (b+2^h*z)) = k - K h b) :
    (Nat.ModEq (c*3^k) (2^h*(3^(k-K h b)*U h b+val102 (W m (U h (b+2^h*z))))+3^k*r)
      (2^h*(2^m*y)+3^k*b)) ↔ U (h+m) (b+2^h*z) = y ∧ (b+2^h*z) % c = r := by
  have hn : K (h+m) (b+2^h*z) = k := by rw [ksuf104,hd]; omega
  have hband : (K (h+m) (b+2^h*z) = 0 ∧ U (h+m) (b+2^h*z) = 1) ∨
      (0 < K (h+m) (b+2^h*z) ∧ 3^K (h+m) (b+2^h*z) < U (h+m) (b+2^h*z) ∧
        U (h+m) (b+2^h*z) < 2*3^K (h+m) (b+2^h*z) ∧ U (h+m) (b+2^h*z) % 3 ≠ 0) :=
    Conjectures.Collatz.ReturnBand (h+m) _ hx
  rw [hn] at hband
  have ht := hband.resolve_left (by omega)
  rw [← mul_assoc (2^h) (2^m)]
  refine residue104 _ _ _ _ _ _ _ _ _ ?_ ?_ hr ⟨ht.2.1, ht.2.2.1⟩ hy
  · rw [mul_assoc (2^h) (2^m), LingzeCensus.join, affine104, hd, shift]
    have hpow : 3^k = 3^(k-K h b) * 3^K h b := by rw [← pow_add, Nat.sub_add_cancel hk.le]
    rw [hpow]
    ring
  · rw [← pow_add]
    exact Nat.coprime_pow_primes _ _ Nat.prime_three Nat.prime_two (by decide)

private theorem encode104 (h b k y m c r : ℕ) (hb : b < 2^h) (hk : K h b < k)
    (hy : 3^k < y ∧ y < 2*3^k ∧ y % 3 ≠ 0) (_hc : c % 2 = 1) (hr : r < c) :
    ((I (h+m)).filter (fun x => x % (2^h) = b ∧ U (h+m) x = y ∧ x % c = r)).card =
    C102 (k-K h b) m (fun A => if Nat.ModEq (c*3^k) (2^h*(3^(k-K h b)*U h b+A)+3^k*r)
      (2^h*(2^m*y)+3^k*b) then 1 else 0) := by
  classical
  clear _hc
  have hyy := And.intro hy.1 hy.2.1
  have decomp (x : ℕ) (hx : x ∈ I (h+m)) (hx' : x % (2^h) = b) :
      ∃ z ∈ I m, x = b + 2^h*z := by
    have he : x = b + 2^h*(x / 2^h) := by rw [← hx', Nat.mod_add_div]
    exact ⟨_, (memI104 _ _ _ _ hb).mp (he ▸ hx), he⟩
  let P := fun A : Finset ℕ => Nat.ModEq (c*3^k) (2^h*(3^(k-K h b)*U h b+val102 A)+3^k*r)
    (2^h*(2^m*y)+3^k*b)
  have heq : C102 (k-K h b) m (fun A => if Nat.ModEq (c*3^k)
      (2^h*(3^(k-K h b)*U h b+A)+3^k*r) (2^h*(2^m*y)+3^k*b) then 1 else 0) =
      (((Finset.range m).powersetCard (k-K h b)).filter P).card := by
    rw [Finset.card_filter]
    rfl
  rw [heq]
  apply Finset.card_bij (fun x _ => W m (U h x))
  · intro x hx
    obtain ⟨hxI,hxb,hxy,hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨z,hz,rfl⟩ := decomp x hxI hxb
    have hk' := kdetect104 _ _ k y hxI hyy hxy
    rw [ksuf104] at hk'
    have hd : K m (U h (b+2^h*z)) = k - K h b := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hd⟩,
      (weight104 _ _ _ _ _ _ _ _ hxI hk hyy hr hd).mpr ⟨hxy,hxr⟩⟩
  · intro x hx x' hx' he
    obtain ⟨hxI,hxb,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx'I,hx'b,_⟩ := Finset.mem_filter.mp hx'
    obtain ⟨z,hz,rfl⟩ := decomp x hxI hxb
    obtain ⟨z',hz',rfl⟩ := decomp x' hx'I hx'b
    rw [inj104 h b m hz hz' he]
  · intro A hA
    obtain ⟨hpc,hpa⟩ := Finset.mem_filter.mp hA
    obtain ⟨ha,hd⟩ := Finset.mem_powersetCard.mp hpc
    have him := Finset.mem_powerset.mpr ha
    rw [← surj104 h b m] at him
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp him
    have hxI := (memI104 _ _ _ _ hb).mpr hz
    obtain ⟨hxy,hxr⟩ := (weight104 h b k y m c r z hxI hk hyy hr hd).mp hpa
    refine ⟨_, Finset.mem_filter.mpr ⟨hxI, ?_, hxy,hxr⟩,rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem red103 (k X m t : ℕ) :
    Nat.ModEq (3^(k+1)) (3*X + 2^m) (2^m * t) ↔
      t % 3 = 1 ∧ Nat.ModEq (3^k) X (2^m * ((t-1)/3)) := by
  have he (ht : t % 3 = 1) :
      Nat.ModEq (3^(k+1)) (3*X + 2^m) (2^m * t) ↔
      Nat.ModEq (3^k) X (2^m * ((t-1)/3)) := by
    have ht' : 2^m * t = 3 * (2^m * ((t-1)/3)) + 2^m := by
      calc
        _ = 2^m * (3*((t-1)/3)+1) := congrArg (fun y => 2^m*y) (by omega)
        _ = _ := by ring
    rw [ht', pow_succ', Nat.ModEq.add_iff_right (Nat.ModEq.refl (2^m)),
        Nat.ModEq.mul_left_cancel_iff' (by decide : 3 ≠ 0)]
  constructor
  · intro h
    rw [pow_succ'] at h
    have hn : 2^m * 1 ≡ 2^m * t [MOD 3] := by
      rw [mul_one]
      exact Nat.ModEq.modulus_mul_add.symm.trans (h.of_mul_right (3^k))
    have hp : Nat.Coprime 3 (2^m) := (show Nat.Coprime 3 2 by decide).pow_right _
    have ht : t % 3 = 1 := Nat.mod_eq_of_modEq
      (Nat.ModEq.cancel_left_of_coprime hp hn).symm (by decide)
    rw [← pow_succ'] at h
    exact ⟨ht,(he ht).mp h⟩
  · exact fun h => (he h.1).mpr h.2

private theorem unit103 (l B d : ℕ) (A : Finset ℕ)
    (hB : l=0 ∨ B % 3 ≠ 0) (hd : A.card = d) (hk : l+d ≠ 0) :
    (3^d*B + val102 A) % 3 ≠ 0 := by
  cases d with
  | zero =>
    have h0 : A = ∅ := Finset.card_eq_zero.mp hd
    simpa [h0,val102] using hB.resolve_left (by omega)
  | succ d =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let a := A.max' hne
    have ha : a ∈ A := Finset.max'_mem _ _
    have hb : ∀ i ∈ A.erase a, i < a := by
      intro i hi
      exact lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_erase.mp hi).2)
        (Finset.mem_erase.mp hi).1
    have hval := insert102 (A.erase a) a hb
    rw [Finset.insert_erase ha] at hval
    rw [hval,pow_succ',mul_assoc,← add_assoc,← mul_add, Nat.mul_add_mod_self_left]
    intro h
    have hdiv := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    exact (by decide : ¬3 ∣ 2) hdiv

private theorem nil103 (l B d y m : ℕ) (hB : l=0 ∨ B % 3 ≠ 0)
    (hk : l+d ≠ 0) (hy : y % 3 = 0) : F103 l B d m y = 0 := by
  unfold F103 C102
  apply Finset.sum_eq_zero
  intro A hA
  apply ite_eq_right
  intro h
  have h3 : 3 ∣ 3^(l+d) := dvd_pow_self _ hk
  have hm := h.of_dvd h3
  exact unit103 l B d A hB (Finset.mem_powersetCard.mp hA).2 hk
    ((show (3^d * B + val102 A) % 3 = (2^m*y) % 3 from hm).trans
      (by rw [Nat.mul_mod,hy,mul_zero,Nat.zero_mod]))

private theorem turn103 (k : ℕ) : Nat.ModEq (3^(k+1)) (2^(q103 (k+1))) 1 := by
  obtain ⟨a,ha⟩ := LingzeCensus.turn k
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨-(1+3*a),?_⟩
  simp only [q103, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  rw [ha]
  ring

private theorem step103 (l B d m y i : ℕ) (hB : l=0 ∨ B % 3 ≠ 0)
    (hi : i < q103 (l+d+1)) :
    F103 l B (d+1) (m+1) (2^i*y) =
    F103 l B (d+1) m (2^(i+1)*y) +
      (if i ∈ S103 (l+d) y then F103 l B d m (z103 y i) else 0) := by
  have hmem : i ∈ S103 (l+d) y ↔ ok103 (l+d) y i := by
    simp only [S103, Finset.mem_filter, Finset.mem_range, hi, true_and]
  let w := fun z => if Nat.ModEq (3^(l+(d+1))) (3^(d+1)*B+z) (2^m*(2^(i+1)*y))
    then 1 else 0
  have hp : 2^(m+1)*(2^i*y) = 2^m * (2^(i+1)*y) := by rw [pow_succ,pow_succ]; ring
  have hL : F103 l B (d+1) (m+1) (2^i*y) = C102 (d+1) (m+1) w := by
    unfold F103 w
    rw [hp]
  rw [hL, (single102 m d w).1]
  refine congrArg (fun x => C102 (d+1) m w + x) ?_
  have hw (z : ℕ) : w (3*z+2^m) = if 2^(i+1)*y % 3 = 1 ∧
      Nat.ModEq (3^(l+d)) (3^d*B+z) (2^m*z103 y i) then 1 else 0 := by
    unfold w z103
    rw [show 3^(d+1)*B+(3*z+2^m)=3*(3^d*B+z)+2^m by rw [pow_succ]; ring,
      ← Nat.add_assoc l d 1]
    simp only [red103]
  by_cases ht : 2^(i+1)*y % 3 = 1
  · have hc : C102 d m (fun z => w (3*z+2^m)) = F103 l B d m (z103 y i) := by
      unfold F103
      apply congrArg (C102 d m)
      funext z
      simp only [hw, ht, true_and]
    rw [hc]
    by_cases hs : i ∈ S103 (l+d) y
    · rw [ite_eq_left hs]
    · rw [ite_eq_right hs]
      have ha : ¬ (l+d=0 ∨ z103 y i % 3 ≠ 0) := fun h => hs (hmem.mpr ⟨ht,h⟩)
      push Not at ha
      exact nil103 _ _ _ _ _ hB ha.1 ha.2
  · have hs : i ∉ S103 (l+d) y := fun h => ht (hmem.mp h).1
    rw [ite_eq_right hs]
    unfold C102
    apply Finset.sum_eq_zero
    intro A _
    simp only [hw, ht, false_and, ite_false]

private theorem per103 (l B d m y : ℕ) :
    F103 l B (d+1) m (2^q103 (l+d+1)*y) = F103 l B (d+1) m y := by
  have hm : 2^m * (2^q103 (l+d+1)*y) ≡ 2^m*y [MOD 3^(l+(d+1))] := by
    rw [← Nat.add_assoc]
    simpa only [one_mul] using ((turn103 (l+d)).mul_right y).mul_left (2^m)
  unfold F103
  apply congrArg (C102 (d+1) m)
  funext z
  have he : Nat.ModEq (3^(l+(d+1))) (3^(d+1)*B+z) (2^m * (2^q103 (l+d+1)*y)) ↔
      Nat.ModEq (3^(l+(d+1))) (3^(d+1)*B+z) (2^m*y) :=
    ⟨fun h => h.trans hm, fun h => h.trans hm.symm⟩
  simp only [he]

private theorem zero103 (l B d y : ℕ) : F103 l B (d+1) 0 y = 0 := by
  unfold F103 C102
  apply Finset.sum_eq_zero
  intro A hA
  obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp hA
  have := Finset.card_le_card ha
  simp [hc] at this

private theorem recur103 (l B d n y : ℕ) (hB : l=0 ∨ B % 3≠0) (_hy : y % 3≠0) :
    let k := l+d
    let Q := q103 (k+1)
    F103 l B (d+1) n y = (if Q ≤ n then F103 l B (d+1) (n-Q) y else 0) +
      ∑ i ∈ S103 k y, if i < n then F103 l B d (n-1-i) (z103 y i) else 0 := by
  classical
  clear _hy
  intro k Q
  let H := fun i => F103 l B (d+1) (n-i) (2^i*y)
  let L := fun i => if i < n then F103 l B d (n-1-i) (z103 y i) else 0
  have hstep (i : ℕ) (hi : i < Q) :
      H i = H (i+1) + (if ok103 k y i then L i else 0) := by
    by_cases h : i < n
    · unfold H L
      rw [ite_eq_left h, show n-i=n-1-i+1 by omega, show n-(i+1)=n-1-i by omega,
        step103 _ _ _ _ _ _ hB hi]
      have hmem : i ∈ S103 k y ↔ ok103 k y i := by
        simp only [S103, Finset.mem_filter, Finset.mem_range, show i < q103 (k+1) from hi,
          true_and]
      by_cases hok : ok103 k y i
      · rw [ite_eq_left (hmem.mpr hok), ite_eq_left hok]
      · rw [ite_eq_right (mt hmem.mp hok), ite_eq_right hok]
    · simp [H,L,h, show n-i=0 by omega,show n-(i+1)=0 by omega,zero103]
  have htel (j : ℕ) (hj : j ≤ Q) :
      H 0 = H j + ∑ i ∈ Finset.range j, if ok103 k y i then L i else 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega), hstep j (by omega), Finset.sum_range_succ]
      omega
  have h0 : H 0 = F103 l B (d+1) n y := by simp [H]
  have hQ : H Q = if Q ≤ n then F103 l B (d+1) (n-Q) y else 0 := by
    by_cases hn : Q ≤ n
    · rw [ite_eq_left hn]
      exact per103 l B d (n-Q) y
    · rw [ite_eq_right hn]
      unfold H
      rw [show n-Q=0 by omega,zero103]
  have ht := htel Q le_rfl
  rw [h0,hQ,← Finset.sum_filter] at ht
  exact ht

open LingzeCensus

private def V68 (i : ℕ) := (Finset.range (3^i)).filter fun a => a % 3 ≠ 0
private def A68 (n x : ℕ) := W n x
private def B68 (n x : ℕ) := W n (U n x)
private def Y68 (n k x : ℕ) := U (2*n) x % (3^k)
private def S68 (n k : ℕ) (Y : Finset ℕ) :=
  (I (2*n)).filter fun x => K (2*n) x = k ∧ Y68 n k x ∈ Y
private def Match68 (n i a x : ℕ) :=
  Nat.ModEq (3^i) (val102 (A68 n x)) (2^(2*n)*a)
private noncomputable def label68 (n i x : ℕ) : ℕ := by
  classical
  exact if h : ∃ a : ℕ, a < 3^i ∧ Match68 n i a x then h.choose else 0
private def delta68 (k i a b y : ℕ) := (y + 3^(k-i)*(a+3^i-b)) % (3^k)
private def Mix68 (n x y z : ℕ) :=
  (∀ j : ℕ, j < n → U j z % 2 = U j x % 2) ∧
  (∀ j : ℕ, j < n → U (n+j) z % 2 = U (n+j) y % 2)
private noncomputable def N68 (n k i a y : ℕ) :=
  ((I (2*n)).filter fun x => K (2*n) x = k ∧ K n x = i ∧ label68 n i x = a ∧ Y68 n k x = y).card
private def R68 (d k m t : ℕ) :=
  C102 d m (fun z => if Nat.ModEq (3^k) z t then 1 else 0)

private theorem labelMatch68 (n x : ℕ) :
    label68 n (K n x) x < 3^(K n x) ∧ Match68 n (K n x) (label68 n (K n x) x) x := by
  classical
  let i := K n x
  have hq : 2*n ≤ 2*n*q103 i := Nat.le_mul_of_pos_right _ (qpos103 _)
  let a := 2^(2*n*q103 i - 2*n) * val102 (A68 n x)
  have h : ∃ a : ℕ, a < 3^i ∧ Match68 n i a x := by
    refine ⟨a % (3^i), Nat.mod_lt _ (by positivity), ?_⟩
    unfold Match68
    refine Nat.ModEq.trans ?_ ((Nat.mod_modEq a (3^i)).symm.mul_left _)
    unfold a
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hq]
    simpa using (power104 _ _ (2*n) (periodPower103 i)).symm.mul_right (val102 (A68 n x))
  unfold label68
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem labelIff68 (n i a x : ℕ) (hi : K n x = i) (ha : a < 3^i) :
    label68 n i x = a ↔ Match68 n i a x := by
  subst i
  obtain ⟨hl,hm⟩ := labelMatch68 n x
  refine ⟨fun h => h ▸ hm,fun h => ?_⟩
  unfold Match68 at hm h
  exact Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_pow_primes _ _ Nat.prime_three Nat.prime_two (by decide)) (hm.symm.trans h)) hl ha

private theorem labelMem68 (n x : ℕ) (hi : 0 < K n x) : label68 n (K n x) x ∈ V68 (K n x) := by
  obtain ⟨hl,hm⟩ := labelMatch68 n x
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,?_⟩
  have hu := unit103 0 0 (K n x) (A68 n x) (Or.inl rfl) rfl (by omega)
  simp only [mul_zero,zero_add] at hu
  unfold Match68 at hm
  intro h
  have hv : Nat.ModEq 3 (val102 (A68 n x)) (2^(2*n)*label68 n (K n x) x) :=
    hm.of_dvd (dvd_pow_self _ hi.ne')
  apply hu
  rw [show val102 (A68 n x) % 3 = _ from hv, Nat.mul_mod,h,mul_zero,Nat.zero_mod]

open Filter in
private theorem finiteChoice68 (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (l : ℝ) (u : ℕ → ℕ)
    (hu : ∀ n, u n ∈ s) (hf : ∀ y ∈ s, Filter.Tendsto (f y) Filter.atTop (nhds l)) :
    Filter.Tendsto (fun n => f (u n) n) Filter.atTop (nhds l) := by
  intro U hU
  have hs : ∀ᶠ n in atTop, ∀ y ∈ s, f y n ∈ U :=
    (eventually_all_finset s).mpr (fun y hy => (hf y hy).eventually hU)
  exact hs.mono (fun n hn => hn (u n) (hu n))

open Filter Asymptotics in
private theorem chooseLimit68 (d i : ℕ) (hi : i ≤ d) :
    Tendsto (fun t : ℕ => (t.choose i:ℝ) / (t:ℝ)^d) atTop
      (nhds ((if i = d then (1:ℝ) else 0) / (i.factorial:ℝ))) := by
  have h1 : IsEquivalent atTop (fun t : ℕ => (t.choose i:ℝ) / (t:ℝ)^d)
      (fun t : ℕ => ((t:ℝ)^i / i.factorial) / (t:ℝ)^d) :=
    (isEquivalent_choose i).div IsEquivalent.refl
  refine h1.tendsto_nhds_iff.mpr ?_
  simp_rw [div_right_comm _ (i.factorial:ℝ)]
  apply Tendsto.div_const
  rcases hi.eq_or_lt with rfl|h
  · rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with t ht
    exact (div_self (pow_ne_zero _ (Nat.cast_ne_zero (R:=ℝ) |>.mpr ht))).symm
  · rw [ite_eq_right h.ne]
    exact (tendsto_pow_div_pow_atTop_zero (𝕜:=ℝ) h).comp tendsto_natCast_atTop_atTop

open Filter in
private theorem asym68 (d Q : ℕ) (hd : 0 < d) (hQ : 0 < Q) (w : ℕ → ℕ)
    (hw : ∀ s : ℕ, Exp102 d (Q^(d-1)) (fun t => C102 d (s+t*Q) w)) :
    Filter.Tendsto (fun n : ℕ => (C102 d n w : ℝ) / (n:ℝ)^d) Filter.atTop
      (nhds (1 / ((Q:ℝ) * (d.factorial:ℝ)))) := by
  have hQ0 : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  let L := 1 / ((Q:ℝ) * (d.factorial:ℝ))
  let F := fun (s n : ℕ) => (C102 d (s+n*Q) w:ℝ) / ((s+n*Q:ℕ):ℝ)^d
  have hF (s : ℕ) : Tendsto (F s) atTop (nhds L) := by
    obtain ⟨a,ha,hc⟩ := hw s
    have hsum : Tendsto (fun n : ℕ => (C102 d (s+n*Q) w:ℝ) / (n:ℝ)^d)
        atTop (nhds ((Q:ℝ)^(d-1) / d.factorial)) := by
      have hlim : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (d+1),
          (a i:ℝ) * ((n.choose i:ℝ) / (n:ℝ)^d)) atTop
          (nhds (∑ i ∈ Finset.range (d+1),
            (a i:ℝ) * ((if i = d then (1:ℝ) else 0) / (i.factorial:ℝ)))) := by
        refine tendsto_finsetSum _ (fun i hi => ?_)
        exact (chooseLimit68 d i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).const_mul _
      have hl : (∑ i ∈ Finset.range (d+1),
            (a i:ℝ) * ((if i = d then (1:ℝ) else 0) / (i.factorial:ℝ))) =
          (Q:ℝ)^(d-1) / d.factorial := by
        rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self _))]
        · simp [ha,div_eq_mul_inv]
        · intro i _ hi
          simp [hi]
      rw [hl] at hlim
      refine hlim.congr' (Eventually.of_forall (fun n => ?_))
      dsimp only at hc ⊢
      rw [hc n,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [Nat.cast_mul,div_eq_mul_inv,mul_assoc])
    have hr : Tendsto (fun n : ℕ => (n:ℝ) / ((s+n*Q:ℕ):ℝ)) atTop (nhds (1/(Q:ℝ))) := by
      simpa only [zero_add,one_mul,Nat.cast_add,Nat.cast_mul,mul_comm (Q:ℝ)] using
        tendsto_add_mul_div_add_mul_atTop_nhds (0:ℝ) s 1 hQ0
    have hl : (Q:ℝ)^(d-1) / d.factorial * (1/(Q:ℝ))^d = L := by
      unfold L
      rw [div_pow,one_pow,show (Q:ℝ)^d = (Q:ℝ)^(d-1) * Q by
        rw [← pow_succ, Nat.sub_add_cancel hd]]
      field_simp
    rw [← hl]
    refine (hsum.mul (hr.pow d)).congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    dsimp only [F]
    rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn))]
  let u := fun n : ℕ => n % Q
  have hu (n : ℕ) : u n ∈ Finset.range Q := Finset.mem_range.mpr (Nat.mod_lt n hQ)
  have lim := finiteChoice68 (Finset.range Q) (fun s n => F s (n/Q)) L u hu
    (fun s _ => (hF s).comp (Nat.tendsto_div_const_atTop hQ.ne'))
  refine lim.congr' (Eventually.of_forall (fun n => ?_))
  dsimp only [F,u]
  rw [Nat.mul_comm (n/Q),Nat.mod_add_div]

private theorem rlim68 (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (t : ℕ → ℕ)
    (ht : ∀ n, t n % 3 ≠ 0) :
    Filter.Tendsto (fun n : ℕ => (R68 d k n (t n) : ℝ) / (n:ℝ)^d) Filter.atTop
      (nhds (1 / (((V68 k).card:ℝ)*(d.factorial:ℝ)))) := by
  have hcard : (V68 k).card = q103 k := by
    have hm : V68 k = (Finset.range (3^k)).filter (fun x => Nat.Coprime (3^k) x) := by
      ext x
      simp only [V68, Finset.mem_filter, Nat.coprime_pow_left_iff hk,
        Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, ne_eq]
    rw [hm]
    change Nat.totient (3^k) = _
    rw [Nat.totient_prime_pow Nat.prime_three hk, q103, ite_eq_right hk.ne',Nat.mul_comm]
  rw [hcard]
  let u n := t n % (3^k)
  have hu (n : ℕ) : u n ∈ V68 k :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),by
      unfold u
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ hk.ne')]
      exact ht n⟩
  have he (n : ℕ) : R68 d k n (t n) = R68 d k n (u n) := by
    unfold R68
    apply congrArg (C102 _ _)
    funext z
    apply if_congr _ rfl rfl
    change z % 3^k = t n % 3^k ↔ z % 3^k = (t n % 3^k) % 3^k
    rw [Nat.mod_mod]
  simp_rw [he]
  apply finiteChoice68 (V68 k) (fun y n => (R68 d k n y : ℝ) / (n:ℝ)^d) _ u hu
  intro y hy
  let w := fun z => if Nat.ModEq (3^k) z y then 1 else 0
  apply asym68 d (q103 k) hd (qpos103 _) w
  intro s
  have hw : ∀ a b, Nat.ModEq (3^k) a b → w a = w b := by
    intro a b h
    apply if_congr _ rfl rfl
    exact ⟨fun v => h.symm.trans v,fun v => h.trans v⟩
  have hp := poly104 _ _ d (periodPower103 k) w hw s
  have he' : top104 (q103 k) d w = q103 k^(d-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [top104,← topSum104]
    have hall : (fun z => ∑ i ∈ Finset.range (q103 k), descend104 w i z) = fun _ => 1 := by
      funext z
      have ht' := countPow104 k (q103 k) (3*z) y hk (qpos103 _) (periodPower103 k)
        (by simp) (Finset.mem_filter.mp hy).2
      apply Nat.eq_of_mul_eq_mul_left (qpos103 k)
      rw [mul_one]
      simpa only [q103,ite_eq_right hk.ne',descend104,w] using ht'
    rw [hall,topConst104,one_mul,Nat.succ_sub_one]
  rwa [he'] at hp

private theorem kadd68 (n m x : ℕ) : K (n+m) x = K n x + K m (U n x) := by
  induction m with
  | zero => simp [K,W]
  | succ m ih =>
    rw [← Nat.add_assoc, ks, ks m, ih, LingzeCensus.join]
    split <;> omega

private theorem splitK68 (n x : ℕ) : K (2*n) x = K n x + (B68 n x).card := by
  rw [two_mul, kadd68]
  rfl

private theorem bij68 (n : ℕ) :
    Set.BijOn (fun x => (A68 n x,B68 n x)) (↑(I (2*n)))
      (↑((Finset.range n).powerset ×ˢ (Finset.range n).powerset)) := by
  let f := fun x => (A68 n x,B68 n x)
  let S := (Finset.range n).powerset ×ˢ (Finset.range n).powerset
  have hm : Set.MapsTo f (↑(I (2*n))) (↑S) := by
    intro x _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hin : Set.InjOn f (↑(I (2*n))) := by
    intro x hx y hy hxy
    obtain ⟨ha,hb⟩ := Prod.mk.inj hxy
    have hw : W (2*n) x = W (2*n) y := by
      ext j
      by_cases hj : j < n
      · have hh := Finset.ext_iff.mp ha j
        simp only [A68, W, Finset.mem_filter, Finset.mem_range, hj,
          show j < 2*n by omega, true_and] at hh ⊢
        exact hh
      · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
        have hh := Finset.ext_iff.mp hb u
        simp only [B68, W, Finset.mem_filter, Finset.mem_range, LingzeCensus.join,
          show n+u < 2*n ↔ u < n by omega] at hh ⊢
        exact hh
    have hsub : W (2*n) x ⊆ Finset.range (2*n) := Finset.filter_subset _ _
    obtain ⟨v,_,hu⟩ := Conjectures.Collatz.ReturnWord (2*n) (W (2*n) x) hsub
    exact (hu x ⟨hx,rfl⟩).trans (hu y ⟨hy,hw.symm⟩).symm
  have him : (I (2*n)).image f = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact hm hx
    · rw [Finset.card_image_of_injOn hin]
      simp only [S, Finset.card_product, Finset.card_powerset, Finset.card_range,
        I, Nat.card_Ico, pow_succ, two_mul n, pow_add]
      omega
  refine ⟨hm,hin,?_⟩
  intro a ha
  change a ∈ S at ha
  rw [← him] at ha
  exact Finset.mem_image.mp ha

private theorem mod68 (n k x : ℕ) (hk : K (2*n) x = k) :
    Nat.ModEq (3^k) (2^(2*n)*Y68 n k x)
      (3^(k-K n x)*val102 (A68 n x) + 2^n*val102 (B68 n x)) := by
  have h := splitK68 n x
  rw [hk] at h
  have hk' : k - K n x = K n (U n x) := by
    change k = K n x + K n (U n x) at h
    omega
  have he : 2^(2*n)*U (2*n) x = 3^k*x +
      (3^(k-K n x)*val102 (A68 n x) + 2^n*val102 (B68 n x)) := by
    rw [two_mul, pow_add, mul_assoc, LingzeCensus.join, affine104, hk',
      h, pow_add]
    change 2^n * (3^K n (U n x) * U n x + val102 (B68 n x)) =
      3^K n x * 3^K n (U n x) * x +
      (3^K n (U n x)*val102 (A68 n x) + 2^n*val102 (B68 n x))
    rw [mul_add, mul_left_comm (2^n) (3^K n (U n x)), affine104]
    unfold A68
    ring
  refine ((Nat.mod_modEq _ _).mul_left (2^(2*n))).trans ?_
  rw [he]
  exact Nat.ModEq.modulus_mul_add

private theorem parity68 (n x y : ℕ) :
    W n x = W n y ↔ ∀ j : ℕ, j < n → U j x % 2 = U j y % 2 := by
  constructor
  · intro he j hj
    have h := Finset.ext_iff.mp he j
    simp only [W, Finset.mem_filter, Finset.mem_range, hj, true_and] at h
    omega
  · intro h
    ext j
    simp only [W, Finset.mem_filter, Finset.mem_range]
    by_cases hj : j < n
    · rw [h j hj]
    · simp [hj]

private theorem mixAB68 (n x y z : ℕ) :
    Mix68 n x y z ↔ A68 n z = A68 n x ∧ B68 n z = B68 n y := by
  simp only [Mix68,A68,B68,parity68,LingzeCensus.join]

private theorem labelRel68 (n k i a x : ℕ) (hk : K (2*n) x = k) (hi : K n x = i)
    (hm : Match68 n i a x) :
    Nat.ModEq (3^k) (2^(2*n)*Y68 n k x)
      (2^(2*n)*(3^(k-i)*a) + 2^n*val102 (B68 n x)) := by
  have hle : i ≤ k := by have := splitK68 n x; omega
  unfold Match68 at hm
  have hp := hm.mul_left' (3^(k-i))
  rw [← pow_add, Nat.sub_add_cancel hle, mul_left_comm _ (2^(2*n))] at hp
  have h := mod68 n k x hk
  rw [hi] at h
  exact h.trans (hp.add_right _)

private theorem labelDiff68 (n k i a b t x y : ℕ) (hi : i ≤ k) (hb : b < 3^i)
    (hx : x < 3^k)
    (hx' : Nat.ModEq (3^k) (2^(2*n)*x) (2^(2*n)*(3^(k-i)*a) + t))
    (hy' : Nat.ModEq (3^k) (2^(2*n)*y) (2^(2*n)*(3^(k-i)*b) + t)) :
    x = delta68 k i a b y := by
  let w := 2^(2*n)
  let d := 3^(k-i)
  let z := a+3^i-b
  have hz : b + z = a+3^i := by unfold z; omega
  have hd : d * 3^i = 3^k := by unfold d; rw [← pow_add, Nat.sub_add_cancel hi]
  have he : w*(d*b)+t+w*(d*z) = 3^k*w + (w*(d*a)+t) := by
    calc
      _ = w * (d * (b+z)) + t := by ring
      _ = w * (d * a + 3^k) + t := by rw [hz,mul_add,hd]
      _ = _ := by ring
  have hm : w*(y+d*z) ≡ w*(d*a)+t [MOD 3^k] := by
    rw [mul_add]
    refine (hy'.add_right (w*(d*z))).trans ?_
    change w*(d*b)+t+w*(d*z) ≡ w*(d*a)+t [MOD 3^k]
    rw [he]
    exact Nat.ModEq.modulus_mul_add
  have hp : Nat.Coprime (3^k) w :=
    Nat.coprime_pow_primes _ _ Nat.prime_three Nat.prime_two (by decide)
  exact (Nat.mod_eq_of_modEq (Nat.ModEq.cancel_left_of_coprime hp (hm.trans hx'.symm)) hx).symm

private theorem mix68 (n k x y : ℕ) (Y : Finset ℕ) (hx : x ∈ S68 n k Y) (hy : y ∈ S68 n k Y) :
    (∃ z ∈ S68 n k Y, Mix68 n x y z) ↔
      K n x = K n y ∧ delta68 k (K n x) (label68 n (K n x) x)
        (label68 n (K n y) y) (Y68 n k y) ∈ Y := by
  obtain ⟨hyI,hyk,hyY⟩ := Finset.mem_filter.mp hy
  have hmix (z : ℕ) (ha : A68 n z = A68 n x) (hb : B68 n z = B68 n y) :
      K (2*n) z = k ↔ K n x = K n y := by
    rw [splitK68] at hyk ⊢
    have htt : K n z = K n x := congrArg Finset.card ha
    rw [htt,hb]
    omega
  have hdelta (z : ℕ) (ha : A68 n z = A68 n x) (hb : B68 n z = B68 n y)
      (hzk : K (2*n) z = k) :
      Y68 n k z = delta68 k (K n x) (label68 n (K n x) x)
        (label68 n (K n y) y) (Y68 n k y) := by
    have hi := (hmix z ha hb).mp hzk
    obtain ⟨_,hax⟩ := labelMatch68 n x
    obtain ⟨hby,hby'⟩ := labelMatch68 n y
    have hz : K n z = K n x := congrArg Finset.card ha
    have haz : Match68 n (K n x) (label68 n (K n x) x) z := by
      unfold Match68 at hax ⊢
      rw [ha]
      exact hax
    have hr := labelRel68 n k _ _ z hzk hz haz
    rw [hb] at hr
    rw [hi] at hr ⊢
    have hle : K n y ≤ k := by have := splitK68 n y; omega
    exact labelDiff68 n k _ _ _ _ _ _ hle hby (Nat.mod_lt _ (by positivity)) hr
      (labelRel68 n k _ _ y hyk rfl hby')
  constructor
  · rintro ⟨z,hz,hm⟩
    obtain ⟨_,hzk,hzY⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := (mixAB68 n x y z).mp hm
    rw [hdelta z ha hb hzk] at hzY
    exact ⟨(hmix z ha hb).mp hzk,hzY⟩
  · rintro ⟨hi,hD⟩
    have hxI := (Finset.mem_filter.mp hx).1
    have hp := (bij68 n).1 hxI
    have hq := (bij68 n).1 hyI
    have hm : (A68 n x,B68 n y) ∈ (Finset.range n).powerset ×ˢ (Finset.range n).powerset :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).1,(Finset.mem_product.mp hq).2⟩
    obtain ⟨z,hz,he⟩ := (bij68 n).2.2 hm
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    have hzk := (hmix z ha hb).mpr hi
    rw [← hdelta z ha hb hzk] at hD
    exact ⟨z, Finset.mem_filter.mpr ⟨hz,hzk,hD⟩, (mixAB68 n x y z).mpr ⟨ha,hb⟩⟩

private theorem labelEnd68 (n k x : ℕ) (hx : K (2*n) x = k) (hi : K n x = k) :
    label68 n k x = Y68 n k x := by
  have hB : B68 n x = ∅ := Finset.card_eq_zero.mp (by have := splitK68 n x; omega)
  apply (labelIff68 n k (Y68 n k x) x hi (Nat.mod_lt _ (by positivity))).mpr
  have hm := (mod68 n k x hx).symm
  rw [hi, Nat.sub_self, pow_zero, one_mul, hB] at hm
  have hnil : val102 ∅ = 0 := by simp [val102]
  rw [hnil, mul_zero, add_zero] at hm
  exact hm

private theorem mixEdge68 (n k x y : ℕ) (Y : Finset ℕ) (hx : x ∈ S68 n k Y)
    (hy : y ∈ S68 n k Y) (hs : K n x = K n y) (he : K n x = 0 ∨ K n x = k) :
    ∃ z ∈ S68 n k Y, Mix68 n x y z := by
  rcases he with he | he
  · have hx0 : A68 n x = ∅ := Finset.card_eq_zero.mp he
    have hy0 : A68 n y = ∅ := Finset.card_eq_zero.mp (hs.symm.trans he)
    exact ⟨y, hy, (mixAB68 n x y y).mpr ⟨hy0.trans hx0.symm,rfl⟩⟩
  · have hKx := (Finset.mem_filter.mp hx).2.1
    have hKy := (Finset.mem_filter.mp hy).2.1
    rw [splitK68] at hKx hKy
    have hx0 : B68 n x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hy0 : B68 n y = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨x, hx, (mixAB68 n x y x).mpr ⟨rfl,hx0.trans hy0.symm⟩⟩

private theorem invDelta68 (k i a b y : ℕ) (hi : i ≤ k) (ha : a < 3^i) (hb : b < 3^i)
    (hy : y < 3^k) : delta68 k i b a (delta68 k i a b y) = y := by
  have he : a + 3^i - b + (b + 3^i - a) = 3^i * 2 := by omega
  unfold delta68
  rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.mul_add, he, ← Nat.mul_assoc,
    ← Nat.pow_add, Nat.sub_add_cancel hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

private theorem sym68 (k i a b : ℕ) (hi : i ≤ k) (ha : a < 3^i) (hb : b < 3^i)
    (Y : Finset ℕ) (hy : Y ⊆ V68 k) :
    (Y.filter fun y => delta68 k i a b y ∈ Y).card =
      (Y.filter fun y => delta68 k i b a y ∈ Y).card := by
  have ltY (y : ℕ) (h : y ∈ Y) : y < 3^k :=
    Finset.mem_range.mp (Finset.mem_filter.mp (hy h)).1
  apply Finset.card_bij (fun y _ => delta68 k i a b y)
  · intro y h
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hy₂, by rw [invDelta68 k i a b y hi ha hb (ltY y hy₁)]; exact hy₁⟩
  · intro y h z g he
    have he' := congrArg (delta68 k i b a) he
    rw [invDelta68 k i a b y hi ha hb (ltY y (Finset.mem_filter.mp h).1),
      invDelta68 k i a b z hi ha hb (ltY z (Finset.mem_filter.mp g).1)] at he'
    exact he'
  · intro y h
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_filter.mp h
    have he := invDelta68 k i b a y hi hb ha (ltY y hy₁)
    exact ⟨_, Finset.mem_filter.mpr ⟨hy₂, he.symm ▸ hy₁⟩,he⟩

private theorem factorMod68 (n k i a y x : ℕ) (hi : i ≤ k) (ha : a < 3^i)
    (hy : y < 3^k) (hk : K (2*n) x = k) (hx : K n x = i) (hm : Match68 n i a x) :
    Y68 n k x = y ↔ Nat.ModEq (3^k) (val102 (B68 n x)) (2^n*(y+3^k-3^(k-i)*a)) := by
  have he := mod68 n k x hk
  rw [hx] at he
  unfold Match68 at hm
  have hl := hm.mul_left' (3^(k-i))
  rw [← pow_add, Nat.sub_add_cancel hi] at hl
  have ht := he.trans (hl.add_right (2^n * val102 (B68 n x)))
  have hle : 3^(k-i)*a ≤ y+3^k := by
    have hp := Nat.mul_le_mul_left (3^(k-i)) ha.le
    rw [← pow_add, Nat.sub_add_cancel hi] at hp
    exact hp.trans (Nat.le_add_left _ _)
  have hp : Nat.ModEq (3^k)
      (3^(k-i)*(2^(2*n)*a) + 2^n*(2^n*(y+3^k-3^(k-i)*a))) (2^(2*n)*y) := by
    have hsum : 3^(k-i)*(2^(2*n)*a) + 2^n*(2^n*(y+3^k-3^(k-i)*a)) =
        2^(2*n)*(y+3^k) := by
      rw [mul_left_comm (3^(k-i)), ← mul_assoc (2^n), ← pow_add, ← two_mul n,
        ← mul_add, Nat.add_sub_of_le hle]
    rw [hsum]
    exact Nat.add_modEq_right.mul_left _
  constructor
  · intro h
    rw [h] at ht
    exact Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_pow_primes _ _ Nat.prime_three Nat.prime_two (by decide))
      (Nat.ModEq.add_left_cancel' _ (ht.symm.trans hp.symm))
  · intro h
    have he' := ht.trans ((h.mul_left (2^n)).add_left _)
    exact (Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_pow_primes _ _ Nat.prime_three Nat.prime_two (by decide))
      (he'.trans hp)).eq_of_lt_of_lt (Nat.mod_lt _ (by positivity)) hy

private def part68 (d k n t : ℕ) :=
  ((Finset.range n).powersetCard d).filter (fun A => Nat.ModEq (3^k) (val102 A) t)

private theorem cardPart68 (d k n t : ℕ) : R68 d k n t = (part68 d k n t).card := by
  unfold part68
  rw [Finset.card_filter]
  rfl
private theorem factor68 (n k i a y : ℕ) (hi : i ≤ k) (ha : a < 3^i) (hy : y < 3^k) :
    N68 n k i a y = R68 i i n (2^(2*n)*a) *
      R68 (k-i) k n (2^n*(y+3^k-3^(k-i)*a)) := by
  rw [cardPart68, cardPart68, ← Finset.card_product]
  unfold N68
  apply Finset.card_bij (fun x _ => (A68 n x, B68 n x))
  · intro x hx
    obtain ⟨hxI,hk,hx,hl,hY⟩ := Finset.mem_filter.mp hx
    have hAB := Finset.mem_product.mp ((bij68 n).1 hxI)
    have hm := (labelIff68 n i a x hx ha).mp hl
    have hc := splitK68 n x
    have hb : (B68 n x).card = k-i := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hAB.1,hx⟩,hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.mem_powerset.mp hAB.2,hb⟩,(factorMod68 n k i a y x hi ha hy hk hx hm).mp hY⟩⟩
  · intro x hx z hz he
    exact (bij68 n).2.1 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hz).1 he
  · rintro ⟨A,B⟩ hAB
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hAB
    obtain ⟨hAc,hm⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBc,hb⟩ := Finset.mem_filter.mp hB
    obtain ⟨hAs,hAk⟩ := Finset.mem_powersetCard.mp hAc
    obtain ⟨hBs,hBk⟩ := Finset.mem_powersetCard.mp hBc
    have hp : (A,B) ∈ (Finset.range n).powerset ×ˢ (Finset.range n).powerset :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hAs,Finset.mem_powerset.mpr hBs⟩
    obtain ⟨x,hxI,he⟩ := (bij68 n).2.2 hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hx : K n x = i := hAk
    have hk : K (2*n) x = k := by rw [splitK68, hx, hBk, Nat.add_sub_of_le hi]
    exact ⟨x,Finset.mem_filter.mpr ⟨hxI,hk,hx,(labelIff68 n i a x hx ha).mpr hm,
      (factorMod68 n k i a y x hi ha hy hk hx hm).mpr hb⟩,rfl⟩

private theorem total68 (n k : ℕ) (Y : Finset ℕ) (hk : 0 < k) (hy : Y ⊆ V68 k) :
    (S68 n k Y).card = ∑ y ∈ Y, R68 k k (2*n) (2^(2*n)*y) := by
  have hpos : 0 < 3^k := lt_trans Nat.zero_lt_one
    (one_lt_pow₀ (by decide : (1:ℕ) < 3) hk.ne')
  unfold S68
  rw [← Finset.filter_filter, ← Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.sum_congr rfl
  intro y hY
  have hy' := Finset.mem_range.mp (Finset.mem_filter.mp (hy hY)).1
  have he (x : ℕ) (hx : K (2*n) x = k) :
      Y68 n k x = y ↔ Nat.ModEq (3^k) (val102 (W (2*n) x)) (2^(2*n)*y) := by
    have ha : Nat.ModEq (3^k) (2^(2*n)*Y68 n k x) (val102 (W (2*n) x)) := by
      refine ((Nat.mod_modEq _ _).mul_left _).trans ?_
      rw [affine104, hx]
      exact Nat.ModEq.modulus_mul_add
    constructor
    · intro h
      rw [h] at ha
      exact ha.symm
    · intro h
      exact (Nat.ModEq.cancel_left_of_coprime
        (Nat.coprime_pow_primes _ _ Nat.prime_three Nat.prime_two (by decide))
        (ha.trans h)).eq_of_lt_of_lt (Nat.mod_lt _ hpos) hy'
  rw [cardPart68]
  apply Finset.card_bij (fun x _ => W (2*n) x)
  · intro x hx
    obtain ⟨hx',he'⟩ := Finset.mem_filter.mp hx
    have h := (Finset.mem_filter.mp hx').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.filter_subset _ _,h⟩,(he x h).mp he'⟩
  · intro x hx z hz hxz
    have hxI := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hzI := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    have hu := Conjectures.Collatz.ReturnWord (2*n) (W (2*n) x) (Finset.filter_subset _ _)
    exact hu.unique ⟨hxI,rfl⟩ ⟨hzI,hxz.symm⟩
  · intro A hA
    obtain ⟨hpc,hm⟩ := Finset.mem_filter.mp hA
    obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp hpc
    obtain ⟨x,⟨hxI,hx⟩,_⟩ := Conjectures.Collatz.ReturnWord (2*n) A hsub
    change W (2*n) x = A at hx
    subst A
    exact ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hxI,hc⟩,(he x hc).mpr hm⟩,rfl⟩

open Filter in
private theorem ratio68 (k i a b c : ℕ) (hk : i ≤ k) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u v w : ℕ → ℕ)
    (hu : Filter.Tendsto (fun n : ℕ => (u n : ℝ) / (n:ℝ)^i) Filter.atTop (nhds (1/((a:ℝ)*(i.factorial:ℝ)))))
    (hv : Filter.Tendsto (fun n : ℕ => (v n : ℝ) / (n:ℝ)^(k-i)) Filter.atTop (nhds (1/((b:ℝ)*((k-i).factorial:ℝ)))))
    (hw : Filter.Tendsto (fun n : ℕ => (w n : ℝ) / (n:ℝ)^k) Filter.atTop (nhds ((c:ℝ)*2^k/((b:ℝ)*(k.factorial:ℝ))))) :
    Filter.Tendsto (fun n : ℕ => (u n : ℝ) * (v n : ℝ) / (w n : ℝ)) Filter.atTop
      (nhds ((k.choose i : ℝ) / (2^k*(a:ℝ)*(c:ℝ)))) := by
  have hp (j : ℕ) : (0:ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn : (c:ℝ)*2^k/((b:ℝ)*(k.factorial:ℝ)) ≠ 0 := by
    have := hp k
    positivity
  have h := (hu.mul hv).div hw hn
  have he : 1/((a:ℝ)*i.factorial) * (1/((b:ℝ)*(k-i).factorial)) /
      ((c:ℝ)*2^k/((b:ℝ)*k.factorial)) = (k.choose i:ℝ) / (2^k*a*c) := by
    have hid : (k.choose i:ℝ) * i.factorial * (k-i).factorial = k.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hpi := hp i
    have hpk := hp k
    have hpki := hp (k-i)
    field_simp
    rw [← hid]
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  simp only [Pi.div_apply]
  rw [div_mul_div_comm,← pow_add,Nat.add_sub_of_le hk,
    div_div_div_cancel_right₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hn))]

open Filter in
private theorem scale68 (k b : ℕ) (u : ℕ → ℕ)
    (hu : Filter.Tendsto (fun n : ℕ => (u n : ℝ)/(n:ℝ)^k) Filter.atTop (nhds (1/((b:ℝ)*(k.factorial:ℝ))))) :
    Filter.Tendsto (fun n : ℕ => (u (2*n) : ℝ)/(n:ℝ)^k) Filter.atTop
      (nhds (2^k/((b:ℝ)*(k.factorial:ℝ)))) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have h := (hu.comp ht).const_mul ((2:ℝ)^k)
  rw [← mul_div_assoc,mul_one] at h
  refine h.congr' (Eventually.of_forall (fun n => ?_))
  dsimp only [Function.comp_apply]
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))]

private noncomputable def P68 (n k : ℕ) (Y : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (S68 n k Y ×ˢ S68 n k Y).filter (fun p =>
    (∃ z ∈ S68 n k Y, Mix68 n p.1 p.2 z) ∧ (∃ z ∈ S68 n k Y, Mix68 n p.2 p.1 z))

private noncomputable def F68 (n k i : ℕ) (Y : Finset ℕ) :=
  (P68 n k Y).filter fun p => K n p.1 = i

private def edge68 (n k i : ℕ) (Y : Finset ℕ) := (S68 n k Y).filter fun x => K n x = i

private noncomputable def D68 (n k i a b : ℕ) (Y : Finset ℕ) :=
  (edge68 n k i Y).filter fun x => label68 n i x = a ∧ delta68 k i b a (Y68 n k x) ∈ Y

private def Ysub68 (k i a b : ℕ) (Y : Finset ℕ) := Y.filter fun y => delta68 k i b a y ∈ Y

private theorem fst68 {n k : ℕ} {Y : Finset ℕ} {x y : ℕ} (h : (x,y) ∈ P68 n k Y) :
    x ∈ S68 n k Y ∧ y ∈ S68 n k Y ∧ K n x = K n y := by
  classical
  have ⟨h0,h1,_⟩ := Finset.mem_filter.mp h
  have ⟨hx,hy⟩ := Finset.mem_product.mp h0
  exact ⟨hx,hy, ((mix68 n k x y Y hx hy).mp h1).1⟩

private theorem parts68 (n k : ℕ) (Y : Finset ℕ) (hk : 0 < k) :
    (P68 n k Y).card = (edge68 n k 0 Y).card^2 + (edge68 n k k Y).card^2 +
      ∑ i ∈ Finset.Ico 1 k, (F68 n k i Y).card := by
  classical
  have ht (p : ℕ × ℕ) (hp : p ∈ P68 n k Y) : K n p.1 ∈ Finset.range (k+1) := by
    have hx := (Finset.mem_filter.mp (fst68 hp).1).2.1
    rw [splitK68] at hx
    exact Finset.mem_range.mpr (by omega)
  have he (i : ℕ) (hi : i=0 ∨ i=k) :
      (F68 n k i Y).card = (edge68 n k i Y).card^2 := by
    have hset : F68 n k i Y = edge68 n k i Y ×ˢ edge68 n k i Y := by
      ext ⟨x,y⟩
      constructor
      · intro h
        obtain ⟨hp,hi'⟩ := Finset.mem_filter.mp h
        obtain ⟨hx,hy,hxy⟩ := fst68 hp
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx,hi'⟩,Finset.mem_filter.mpr ⟨hy,hxy.symm.trans hi'⟩⟩
      · intro h
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
        obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,
          mixEdge68 n k x y Y hx hy (hx'.trans hy'.symm) (hx'.symm ▸ hi),
          mixEdge68 n k y x Y hy hx (hy'.trans hx'.symm) (hy'.symm ▸ hi)⟩,hx'⟩
    rw [hset,Finset.card_product,pow_two]
  have hh := Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => K n p.1) ht
  change (P68 n k Y).card = ∑ i ∈ Finset.range (k+1), (F68 n k i Y).card at hh
  rw [hh,Finset.sum_range_succ,he k (Or.inr rfl)]
  have hsplit := Finset.sum_range_add_sum_Ico (fun i => (F68 n k i Y).card) hk
  rw [← hsplit,Finset.sum_range_one, he 0 (Or.inl rfl)]
  exact Nat.add_right_comm _ _ _

private theorem Dsum68 (n k i a b : ℕ) (Y : Finset ℕ) :
    (D68 n k i a b Y).card = ∑ y ∈ Ysub68 k i a b Y, N68 n k i a y := by
  have hf (x : ℕ) (h : x ∈ D68 n k i a b Y) : Y68 n k x ∈ Ysub68 k i a b Y := by
    obtain ⟨hx,_,hh⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2,hh⟩
  rw [Finset.card_eq_sum_card_fiberwise hf]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨hy,hb⟩ := Finset.mem_filter.mp hy
  unfold N68
  congr 1
  ext x
  simp only [D68,edge68,S68,Finset.mem_filter]
  by_cases he : Y68 n k x = y
  · simp [he,hy,hb,and_assoc]
  · simp [he]

private theorem Esum68 (n k i : ℕ) (Y : Finset ℕ) (hi : 0 < i) :
    (F68 n k i Y).card =
      ∑ a ∈ V68 i, ∑ b ∈ V68 i, (D68 n k i a b Y).card * (D68 n k i b a Y).card := by
  classical
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (label68 n i p.1,label68 n i p.2)
  have hf (p : ℕ × ℕ) (h : p ∈ F68 n k i Y) : f p ∈ V68 i ×ˢ V68 i := by
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp h
    have hy := (fst68 hp).2.2.symm.trans hx
    refine Finset.mem_product.mpr ⟨?_,?_⟩
    · simpa only [hx] using labelMem68 n p.1 (by omega)
    · simpa only [hy] using labelMem68 n p.2 (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hf, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.card_product]
  congr 1
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨hh,hlab⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hxi⟩ := Finset.mem_filter.mp hh
    obtain ⟨hx,hy,hxy⟩ := fst68 hp
    have hyi := hxy.symm.trans hxi
    obtain ⟨ha,hb⟩ := Prod.mk.inj hlab
    obtain ⟨_,hm,hm'⟩ := Finset.mem_filter.mp hp
    have ht := ((mix68 n k x y Y hx hy).mp hm).2
    have ht' := ((mix68 n k y x Y hy hx).mp hm').2
    change K n x = i at hxi
    change label68 n i x = a at ha
    change label68 n i y = b at hb
    rw [hxi,hyi,ha,hb] at ht ht'
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,hxi⟩,ha,ht'⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy,hyi⟩,hb,ht⟩⟩
  · intro h
    obtain ⟨xmem,ymem⟩ := Finset.mem_product.mp h
    obtain ⟨hx,ha,ht⟩ := Finset.mem_filter.mp xmem
    obtain ⟨hy,hb,ht'⟩ := Finset.mem_filter.mp ymem
    obtain ⟨hx,hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyi⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx,hy⟩,?_,?_⟩,hxi⟩,Prod.ext ha hb⟩
    · apply (mix68 n k x y Y hx hy).mpr
      exact ⟨hxi.trans hyi.symm,by rw [hxi,hyi,ha,hb]; exact ht'⟩
    · apply (mix68 n k y x Y hy hx).mpr
      exact ⟨hyi.trans hxi.symm,by rw [hxi,hyi,ha,hb]; exact ht⟩

private theorem algebra68 (k i : ℕ) (Y : Finset ℕ) (hi : i ≤ k) (hy : Y ⊆ V68 k) :
    let r : ℝ := (k.choose i : ℝ) / (2^k*((V68 i).card:ℝ)*(Y.card:ℝ))
    (∑ a ∈ V68 i, ∑ b ∈ V68 i, (((Ysub68 k i a b Y).card:ℝ)*r) * (((Ysub68 k i b a Y).card:ℝ)*r)) =
      ((k.choose i:ℝ)^2 * (∑ a ∈ V68 i, ∑ b ∈ V68 i, (((Y.filter (fun y => delta68 k i a b y ∈ Y)).card:ℝ)/(Y.card:ℝ))^2) / ((V68 i).card:ℝ)^2) / (4:ℝ)^k := by
  have h4 : (4:ℝ)^k = ((2:ℝ)^k)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  dsimp only
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
  unfold Ysub68
  rw [sym68 k i b a hi hb' ha' Y hy, h4]
  simp only [mul_inv_rev]
  ring

private theorem powUnitNum68 (n x : ℕ) (hx : x % 3 ≠ 0) : (2^n*x) % 3 ≠ 0 := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h1|h2
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h1)
  · exact hx (Nat.mod_eq_zero_of_dvd h2)

open Filter in
private theorem normS68 (k : ℕ) (Y : Finset ℕ) (hk : 0 < k) (hy : Y ⊆ V68 k) :
    Filter.Tendsto (fun n : ℕ => ((S68 n k Y).card : ℝ) / (n:ℝ)^k) Filter.atTop
      (nhds ((Y.card:ℝ)*2^k/(((V68 k).card:ℝ)*(k.factorial:ℝ)))) := by
  let L := (2:ℝ)^k / (((V68 k).card:ℝ) * k.factorial)
  have h : Tendsto (fun n : ℕ => ∑ y ∈ Y,
      (R68 k k (2*n) (2^(2*n)*y) : ℝ) / (n:ℝ)^k) atTop (nhds (∑ _ ∈ Y, L)) := by
    refine tendsto_finsetSum _ (fun y hY => ?_)
    exact scale68 k _ (fun t => R68 k k t (2^t*y))
      (rlim68 k k hk hk (fun t => 2^t*y)
        (fun t => powUnitNum68 t y (Finset.mem_filter.mp (hy hY)).2))
  unfold L at h
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc] at h
  refine h.congr' (Eventually.of_forall (fun n => ?_))
  dsimp only
  rw [total68 _ _ _ hk hy,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => div_eq_mul_inv _ _)

open Filter in
private theorem posS68 (k : ℕ) (Y : Finset ℕ) (hk : 0 < k) (hy : Y ⊆ V68 k) (hne : Y.Nonempty) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (S68 n k Y).card := by
  have hY := Finset.card_pos.mpr hne
  have hV := hY.trans_le (Finset.card_le_card hy)
  have hF := Nat.factorial_pos k
  have hp : 0 < (Y.card:ℝ)*2^k/(((V68 k).card:ℝ)*(k.factorial:ℝ)) := by positivity
  apply eventually_atTop.mp
  filter_upwards [(normS68 k Y hk hy).eventually (Ioi_mem_nhds hp)] with n hn
  by_contra! he
  have hz : (S68 n k Y).card = 0 := by omega
  simpa [hz] using hn

private theorem normN68 (k i a y : ℕ) (Y : Finset ℕ) (hi : 0 < i) (hi' : i < k)
    (ha : a ∈ V68 i) (hy : Y ⊆ V68 k) (hne : Y.Nonempty) (hym : y ∈ Y) :
    Filter.Tendsto (fun n : ℕ => (N68 n k i a y:ℝ) / ((S68 n k Y).card : ℝ)) Filter.atTop
      (nhds ((k.choose i : ℝ) / (2^k*((V68 i).card:ℝ)*(Y.card:ℝ)))) := by
  have hk := hi.trans hi'
  obtain ⟨hal,ha3⟩ := Finset.mem_filter.mp ha
  obtain ⟨hyl,hy3⟩ := Finset.mem_filter.mp (hy hym)
  have hal' := Finset.mem_range.mp hal
  have hyl' := Finset.mem_range.mp hyl
  have hd : 0 < k-i := Nat.sub_pos_of_lt hi'
  have ht : (y+3^k-3^(k-i)*a) % 3 ≠ 0 := by
    have hle := Nat.mul_le_mul_left (3^(k-i)) hal'.le
    rw [← pow_add,Nat.sub_add_cancel hi'.le] at hle
    have d1 : 3 ∣ 3^k := dvd_pow_self _ hk.ne'
    have d2 : 3 ∣ 3^(k-i)*a := dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _
    omega
  have hu := rlim68 i i hi hi (fun n => 2^(2*n)*a) (fun n => powUnitNum68 _ _ ha3)
  have hv := rlim68 (k-i) k hd hk (fun n => 2^n*(y+3^k-3^(k-i)*a))
    (fun n => powUnitNum68 _ _ ht)
  have h := ratio68 k i (V68 i).card (V68 k).card Y.card hi'.le
    (Finset.card_pos.mpr ⟨a,ha⟩) (Finset.card_pos.mpr ⟨y,hy hym⟩)
    (Finset.card_pos.mpr hne)
    (fun n => R68 i i n (2^(2*n)*a))
    (fun n => R68 (k-i) k n (2^n*(y+3^k-3^(k-i)*a)))
    (fun n => (S68 n k Y).card) hu hv (normS68 k Y hk hy)
  refine h.congr' (Filter.Eventually.of_forall (fun n => ?_))
  simp only [factor68 n k i a y hi'.le hal' hyl', Nat.cast_mul]

private theorem edgeZero68 (k n t : ℕ) (h : Nat.ModEq (3^k) 0 t) :
    R68 0 k n t = 1 := by
  simp [R68, C102, val102, h]

private theorem edgeSum68 (k i n : ℕ) (Y : Finset ℕ) (hk : 0 < k)
    (hi : i=0 ∨ i=k) (hy : Y ⊆ V68 k) :
    (edge68 n k i Y).card =
      ∑ y ∈ Y, R68 k k n (2^(if i = 0 then n else 2*n)*y) := by
  have hmem (x : ℕ) (hx : x ∈ edge68 n k i Y) : Y68 n k x ∈ Y :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
  rw [Finset.card_eq_sum_card_fiberwise (f := Y68 n k) hmem]
  apply Finset.sum_congr rfl
  intro y hY
  have hy' := Finset.mem_range.mp (Finset.mem_filter.mp (hy hY)).1
  let a := if i = 0 then 0 else y
  have hl (x : ℕ) (hp : K (2*n) x = k) (hx : K n x = i) (he : Y68 n k x = y) :
      label68 n i x = a := by
    unfold a
    rcases hi with hi | hi <;> rw [hi] at hx ⊢
    · have h := (labelMatch68 n x).1
      rw [hx, pow_zero] at h
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    · rw [ite_eq_right hk.ne', labelEnd68 n k x hp hx, he]
  have hcount : ((edge68 n k i Y).filter (fun x => Y68 n k x = y)).card =
      N68 n k i a y := by
    unfold N68
    apply congrArg Finset.card
    ext x
    simp only [edge68, S68, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hI,hp,_⟩,hx⟩,he⟩
      exact ⟨hI,hp,hx,hl x hp hx he,he⟩
    · rintro ⟨hI,hp,hx,_,he⟩
      exact ⟨⟨⟨hI,hp,he.symm ▸ hY⟩,hx⟩,he⟩
  rw [hcount]
  unfold a
  rcases hi with hi | hi <;> subst i
  · simp only [ite_true, factor68 n k 0 0 y (Nat.zero_le _) (by simp) hy',
      Nat.sub_zero, mul_zero, edgeZero68 0 n 0 .rfl, one_mul]
    have hmod : Nat.ModEq (3^k) (2^n*(y+3^k)) (2^n*y) :=
      Nat.add_modEq_right.mul_left _
    apply congrArg (C102 k n)
    funext z
    apply if_congr _ rfl rfl
    exact ⟨fun h => h.trans hmod, fun h => h.trans hmod.symm⟩
  · rw [ite_eq_right hk.ne', ite_eq_right hk.ne', factor68 n k k y y le_rfl hy' hy',
      Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel_left,
      edgeZero68 k n _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm, mul_one]

open Filter in
private theorem boundary68 (k i : ℕ) (Y : Finset ℕ) (hk : 0 < k)
    (hi : i=0 ∨ i=k) (hy : Y ⊆ V68 k) (hne : Y.Nonempty) :
    Filter.Tendsto (fun n : ℕ => ((edge68 n k i Y).card:ℝ) / ((S68 n k Y).card:ℝ))
      Filter.atTop (nhds (1 / (2:ℝ)^k)) := by
  have hV : 0 < (V68 k).card := Finset.card_pos.mpr (hne.mono hy)
  have hY := Finset.card_pos.mpr hne
  let t := fun n y : ℕ => 2^(if i = 0 then n else 2*n)*y
  have hlim (y : ℕ) (hy' : y ∈ Y) :
      Tendsto (fun n : ℕ => (R68 k k n (t n y) : ℝ) / ((S68 n k Y).card:ℝ)) atTop
        (nhds (1 / ((2:ℝ)^k * Y.card))) := by
    have ht (n : ℕ) : t n y % 3 ≠ 0 := by
      have hp := (Finset.mem_filter.mp (hy hy')).2
      unfold t
      simp only [ne_eq, ← Nat.dvd_iff_mod_eq_zero] at hp ⊢
      exact fun h => (Nat.prime_three.dvd_mul.mp h).elim
        (fun h' => (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h')) hp
    have h := ratio68 k 0 1 (V68 k).card Y.card (Nat.zero_le _) Nat.zero_lt_one
      hV hY (fun _ => 1) (fun n => R68 k k n (t n y)) (fun n => (S68 n k Y).card)
      (by simp)
      (rlim68 k k hk hk (fun n => t n y) ht) (normS68 k Y hk hy)
    simpa using h
  have hs := tendsto_finsetSum Y hlim
  have he : (∑ _y ∈ Y, 1 / ((2:ℝ)^k * Y.card)) = 1 / (2:ℝ)^k := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [he] at hs
  refine hs.congr' (Eventually.of_forall (fun n => ?_))
  dsimp only
  rw [edgeSum68 k i n Y hk hi hy, Nat.cast_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul, t]

open Filter in
private theorem normD68 (k i a b : ℕ) (Y : Finset ℕ) (hi : 0 < i) (hi' : i < k)
    (ha : a ∈ V68 i) (hy : Y ⊆ V68 k) (hne : Y.Nonempty) :
    Tendsto (fun n : ℕ => ((D68 n k i a b Y).card:ℝ) / ((S68 n k Y).card:ℝ)) atTop
      (nhds (((Ysub68 k i a b Y).card:ℝ)*((k.choose i:ℝ)/(2^k*((V68 i).card:ℝ)*(Y.card:ℝ))))) := by
  simp only [Dsum68,Nat.cast_sum,Finset.sum_div]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine tendsto_finsetSum _ fun y hym => ?_
  exact normN68 k i a y Y hi hi' ha hy hne (Finset.mem_filter.mp hym).1

private noncomputable def target68 (k i : ℕ) (Y : Finset ℕ) : ℝ :=
  (k.choose i:ℝ)^2 * (∑ a ∈ V68 i, ∑ b ∈ V68 i,
    (((Y.filter (fun y => delta68 k i a b y ∈ Y)).card:ℝ)/(Y.card:ℝ))^2) / ((V68 i).card:ℝ)^2

open Filter in
private theorem normF68 (k i : ℕ) (Y : Finset ℕ) (hi : 0 < i) (hi' : i < k)
    (hy : Y ⊆ V68 k) (hne : Y.Nonempty) :
    Tendsto (fun n : ℕ => ((F68 n k i Y).card:ℝ) / ((S68 n k Y).card:ℝ)^2) atTop
      (nhds (target68 k i Y / (4:ℝ)^k)) := by
  simp only [Esum68 _ k i Y hi, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  have ht := algebra68 k i Y hi'.le hy
  dsimp only at ht
  unfold target68
  rw [← ht]
  refine tendsto_finsetSum _ fun a ha => tendsto_finsetSum _ fun b hb => ?_
  simp only [pow_two,← div_mul_div_comm]
  exact (normD68 k i a b Y hi hi' ha hy hne).mul (normD68 k i b a Y hi hi' hb hy hne)

open Filter in
private theorem solve68 (k : ℕ) (Y : Finset ℕ) (hk : 2 ≤ k)
    (hne : Y.Nonempty) (hy : Y ⊆ V68 k) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (S68 n k Y).card) ∧
    Tendsto (fun n : ℕ => ((P68 n k Y).card:ℝ) / ((S68 n k Y).card:ℝ)^2) atTop
      (nhds ((2 + ∑ i ∈ Finset.Ico 1 k, target68 k i Y) / (4:ℝ)^k)) := by
  have hk' : 0 < k := by omega
  refine ⟨posS68 k Y hk' hy hne,?_⟩
  have hend (i : ℕ) (hi : i=0 ∨ i=k) :
      Tendsto (fun n : ℕ => ((edge68 n k i Y).card:ℝ)^2 / ((S68 n k Y).card:ℝ)^2) atTop
        (nhds (1 / (4:ℝ)^k)) := by
    have H := (boundary68 k i Y hk' hi hy hne).pow 2
    have hpow : ((2:ℝ)^k)^2 = (4:ℝ)^k := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    simpa only [div_pow,one_pow,hpow] using H
  have hsum : Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.Ico 1 k, ((F68 n k i Y).card:ℝ) / ((S68 n k Y).card:ℝ)^2)
      atTop (nhds (∑ i ∈ Finset.Ico 1 k, target68 k i Y / (4:ℝ)^k)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    exact normF68 k i Y (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2 hy hne
  have hf := ((hend 0 (Or.inl rfl)).add (hend k (Or.inr rfl))).add hsum
  rw [← add_div,one_add_one_eq_two] at hf
  simpa only [parts68 _ k Y hk',Nat.cast_add,Nat.cast_pow,Nat.cast_sum,add_div,Finset.sum_div] using hf

theorem Conjectures.Collatz.FourthUncolouredCorners : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let Mix : ℕ → ℕ → ℕ → ℕ → Prop := fun n x y z =>
  (∀ j : ℕ, j < n → U j z % 2 = U j x % 2) ∧
  (∀ j : ℕ, j < n → U (n+j) z % 2 = U (n+j) y % 2)
let E : ℕ → Finset ℕ → ℕ := fun n S =>
  ((S ×ˢ S).filter (fun p => (∃ z ∈ S, Mix n p.1 p.2 z) ∧ (∃ z ∈ S, Mix n p.2 p.1 z))).card
let V : ℕ → Finset ℕ := fun i => (Finset.range (3 ^ i)).filter (fun a => a % 3 ≠ 0)
∀ (k : ℕ) (Y : Finset ℕ), 2 ≤ k → Y.Nonempty → Y ⊆ V k →
  let S : ℕ → Finset ℕ := fun n => (I (2*n)).filter (fun x => K (2*n) x = k ∧ U (2*n) x % (3 ^ k) ∈ Y)
  let G : ℕ → ℕ → ℕ → ℝ := fun i a b =>
    (((Y.filter (fun y => (y + 3 ^ (k-i) * (a + 3 ^ i - b)) % (3 ^ k) ∈ Y)).card : ℝ) / (Y.card : ℝ))^2
  let F : ℝ := (2 + ∑ i ∈ Finset.Ico 1 k, (Nat.choose k i : ℝ)^2 *
    (∑ a ∈ V i, ∑ b ∈ V i, G i a b) / ((V i).card : ℝ)^2) / (4 : ℝ)^k
  (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (S n).card) ∧ Filter.Tendsto (fun n => (E n (S n) : ℝ) / ((S n).card : ℝ)^2) Filter.atTop (nhds F))) := by
  classical
  intro T U I K J Mix E V k Y hk hne hy S G F
  have hs : S = (fun n => S68 n k Y) := by
    funext n
    rfl
  have he : (fun n => E n (S68 n k Y)) = (fun n => (P68 n k Y).card) := by
    funext n
    unfold E P68
    apply congrArg Finset.card
    ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  have hf : F = (2 + ∑ i ∈ Finset.Ico 1 k, target68 k i Y) / (4:ℝ)^k := by
    rfl
  rw [hf,hs]
  have hn (n : ℕ) : E n (S68 n k Y) = (P68 n k Y).card := congrFun he n
  simp only [hn]
  exact solve68 k Y hk hne hy
