import Conjectures.Collatz.CensusSparseCutoff

private noncomputable def peak138 (α : ℝ) (v : ℕ) := ⌊α * v⌋₊
private noncomputable def sample138 (α : ℝ) (v : ℕ) := 3 ^ peak138 α v + 1
private noncomputable def table138 (α : ℝ) (r : ℕ) : Finset ℕ := by
  classical
  exact ((Finset.Icc 1 r).filter (fun v : ℕ => (∃ n : ℕ, v = 4^n) ∧ 9^v ≤ r)).image (sample138 α)

private theorem tableMem138 (α : ℝ) (r y : ℕ) : y ∈ table138 α r ↔
    ∃ v : ℕ, (1 ≤ v ∧ v ≤ r) ∧ ((∃ n : ℕ, v = 4^n) ∧ 9^v ≤ r) ∧ sample138 α v = y := by
  classical
  simp only [table138,Finset.mem_image,Finset.mem_filter,Finset.mem_Icc,and_assoc]

private theorem sampleBound138 {α : ℝ} (ha : 2 < α) (v : ℕ) (hv : 1 ≤ v) :
    Nat.log 3 (sample138 α v) = peak138 α v ∧
      3^peak138 α v < sample138 α v ∧ sample138 α v < 2 * 3^peak138 α v ∧
      sample138 α v % 3 ≠ 0 := by
  have h : 1 ≤ peak138 α v := by
    apply Nat.le_floor
    have : (1:ℝ) ≤ v := by exact_mod_cast hv
    push_cast
    nlinarith
  have h3 : 3 ≤ 3 ^ peak138 α v := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) h
  have hd : 3 ∣ 3 ^ peak138 α v := dvd_pow_self _ (by omega)
  have he := Nat.mod_eq_zero_of_dvd hd
  unfold sample138
  refine ⟨Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega),by omega,by omega,by omega⟩

private theorem height138 (α : ℝ) (ha : 2 < α) (ha' : α < 3) :
    Monotone (table138 α) ∧ (∀ r, (table138 α r).sup (fun y => Nat.log 3 y) ≤ 2*r ∧
      ∀ y ∈ table138 α r, 3 ^ Nat.log 3 y < y ∧ y < 2 * 3 ^ Nat.log 3 y ∧ y % 3 ≠ 0) := by
  constructor
  · intro r s hrs y hy
    obtain ⟨v,hv,⟨hn,hg⟩,he⟩ := (tableMem138 _ _ _).mp hy
    exact (tableMem138 _ _ _).mpr ⟨v,⟨hv.1,hv.2.trans hrs⟩,⟨hn,hg.trans hrs⟩,he⟩
  intro r
  constructor
  · apply Finset.sup_le
    intro y hy
    obtain ⟨v,hv,⟨_,hg⟩,rfl⟩ := (tableMem138 _ _ _).mp hy
    rw [(sampleBound138 ha v hv.1).1]
    have hm : peak138 α v ≤ 3 * v := by
      have ha0 : 0 < α := by linarith
      have hle := (Nat.floor_le (show 0 ≤ α * v by positivity)).trans
        (mul_le_mul_of_nonneg_right ha'.le (Nat.cast_nonneg v))
      unfold peak138
      exact_mod_cast hle
    have h9 : 3 ^ (v+1) ≤ (9:ℕ)^v := SparseProof.three_pow_le_nine v hv.1
    have hl' := SparseProof.le_three_pow v
    rw [pow_succ] at h9
    omega
  · intro y hy
    obtain ⟨v,hv,_,rfl⟩ := (tableMem138 _ _ _).mp hy
    rw [(sampleBound138 ha v hv.1).1]
    exact (sampleBound138 ha v hv.1).2

private theorem large138 (α : ℝ) (ha : 40/19 < α) :
    ∃ a : ℝ, 20/19 < a ∧ ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
      a * Real.log (r:ℝ) ≤ (((table138 α r).sup (fun y => Nat.log 3 y) : ℕ) : ℝ) * Real.log 3 := by
  obtain ⟨a,ha1,ha2⟩ := exists_between (show (20:ℝ)/19 < α/2 by linarith)
  refine ⟨a,ha1,fun N => ?_⟩
  obtain ⟨K,hK⟩ := exists_nat_ge (1/(α - 2*a))
  let v := (4:ℕ)^(max N K)
  have hv : 1 ≤ v := by unfold v; exact Nat.one_le_pow _ _ (by decide)
  have hv' : max N K ≤ v := (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hr : v ≤ 9^v := (Nat.lt_pow_self (by decide : 1 < 9)).le
  have hm : sample138 α v ∈ table138 α (9^v) :=
    (tableMem138 _ _ _).mpr ⟨v,⟨hv,hr⟩,⟨⟨_,rfl⟩,le_rfl⟩,rfl⟩
  have he : peak138 α v ≤ (table138 α (9^v)).sup (fun y => Nat.log 3 y) := by
    rw [← (sampleBound138 (by linarith : 2 < α) v hv).1]
    exact Finset.le_sup (f := fun y => Nat.log 3 y) hm
  have hgap : 1 ≤ (v : ℝ) * (α - 2*a) :=
    (div_le_iff₀ (by linarith : 0 < α - 2*a)).mp (hK.trans (by exact_mod_cast (by omega : K ≤ v)))
  have hbase : a * (v:ℝ) * 2 ≤ (peak138 α v : ℝ) := by
    unfold peak138
    linarith only [hgap,Nat.lt_floor_add_one (α * (v:ℝ))]
  refine ⟨9^v,by omega,?_⟩
  have hl9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  rw [Nat.cast_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [hl9]
  have hle := hbase.trans (Nat.cast_le.mpr he)
  linarith only [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ Real.log 3)]

private theorem log138 (δ : ℝ) (_hd : 0 ≤ δ) (hu : δ < 1/19) :
    ∃ N : ℕ, ∀ t v z : ℕ, N ≤ t → (v:ℝ) ≤ δ*t → z ≤ (v+1) * (3^(t+1))^v →
      Real.log (1 + (z:ℝ)) ≤ (t:ℝ)^2 * Real.log 3 / 19 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+δ)/(1/19-δ))
  refine ⟨max N 1, ?_⟩
  intro t v z ht hv hz
  have ht1 : 1 ≤ t := by omega
  have hlarge : 1 + δ ≤ (t:ℝ) * (1/19-δ) :=
    (div_le_iff₀ (sub_pos.mpr hu)).mp (hN.le.trans (Nat.cast_le.mpr (by omega)))
  have hpow : ∀ n : ℕ, 1 ≤ n → n+2 ≤ 3^n := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  have hv' : v ≤ t := by
    have hδ : δ ≤ 1 := by linarith
    exact_mod_cast hv.trans (mul_le_of_le_one_left (Nat.cast_nonneg t) hδ)
  have hsum : 1+z ≤ 3^(t+(t+1)*v) := by
    have hp : 1 ≤ (3^(t+1):ℕ)^v := Nat.succ_le_of_lt (by positivity)
    calc
      1+z ≤ (3^(t+1))^v + (v+1) * (3^(t+1))^v := Nat.add_le_add hp hz
      _ = (v+2)*(3^(t+1))^v := by ring
      _ ≤ 3^(t+(t+1)*v) := by
        rw [pow_add (3:ℕ) t ((t+1)*v),pow_mul]
        exact Nat.mul_le_mul_right _ ((Nat.add_le_add_right hv' 2).trans (hpow t ht1))
  have hc : (1:ℝ)+z ≤ 3^(t+(t+1)*v) := by exact_mod_cast hsum
  have he : (t:ℝ) + (t+1:ℝ)*v ≤ (t:ℝ)^2 / 19 := by
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ (t:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg t)]
  refine (Real.log_le_log (by positivity) hc).trans ?_
  rw [Real.log_pow,show (t:ℝ)^2 * Real.log 3 / 19 = ((t:ℝ)^2/19) * Real.log 3 by ring]
  push_cast
  exact mul_le_mul_of_nonneg_right he (Real.log_nonneg (by norm_num))

private theorem choose138 (g w : ℝ) (hg : 2 < g) (hg3 : g < 3) (hw : g < w) :
    ∃ N : ℕ, ∀ u : ℕ, N ≤ u → ∃ t : ℕ, u ≤ t ∧ (t:ℝ) ≤ w * u ∧
      ∀ n : ℕ, 4^n ≤ t → g * ((4^n:ℕ) : ℝ) ≤ t := by
  have hgp : 0 < g := by linarith
  refine ⟨⌈1 / (w - g)⌉₊ + 1, ?_⟩
  intro u hu
  have hgap : 1 ≤ (u : ℝ) * (w - g) :=
    (div_le_iff₀ (sub_pos.mpr hw)).mp
      (Nat.le_of_ceil_le (by omega : ⌈1 / (w - g)⌉₊ ≤ u))
  let k := Nat.log 4 u
  let v := 4 ^ k
  have hv : v ≤ u := Nat.pow_log_le_self 4 (by omega)
  have hv' : u < 4 ^ (k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hvp : 0 < v := by unfold v; positivity
  let y := ⌈g * (v : ℝ)⌉₊
  have hy : y ≤ 3 * v := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right hg3.le (by positivity)
  have ht : max u y < 4 ^ (k+1) := by
    refine max_lt hv' ?_
    rw [pow_succ]
    change y < v * 4
    omega
  refine ⟨max u y, le_max_left _ _, ?_, ?_⟩
  · rw [Nat.cast_max]
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (by positivity) (by linarith)
    · have hceil : (y : ℝ) < g * (v : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (show (v:ℝ) ≤ u by exact_mod_cast hv) hgp.le
      linarith only [hgap, hceil, hmul]
  · intro n hn
    have hnk : n ≤ k := by
      by_contra! h
      exact (not_le.mpr ht) ((Nat.pow_le_pow_right (by decide : 0 < 4) h).trans hn)
    have hn' : 4^n ≤ v := Nat.pow_le_pow_right (by decide) hnk
    have hmul := mul_le_mul_of_nonneg_left
      (show ((4^n : ℕ) : ℝ) ≤ v by exact_mod_cast hn') hgp.le
    exact hmul.trans (Nat.le_of_ceil_le (le_max_right u y))

open Esythium.ScaleProfileResearch SparseProof in
private theorem prefix138 (h x b : ℕ) (hx : x % 2^h = b) :
    words h x = words h b := by
  have aux (q : ℕ) : words h (b + 2^h*q) = words h b := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      refine Eq.trans ?_ ih
      ext i
      simp only [words, Finset.mem_filter, Finset.mem_range]
      by_cases hi : i < h
      · rw [parity_shift h _ i hi]
      · simp [hi]
  have hq := Nat.mod_add_div x (2^h)
  rw [hx] at hq
  exact hq ▸ aux (x / 2^h)

open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch in
private theorem append138 (h L x : ℕ) :
    words (h+L) x = words h x ∪ (words L (U h x)).image (fun i => h+i) := by
  ext i
  simp only [words, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hi,ho⟩
    by_cases hh : i < h
    · exact Or.inl ⟨hh,ho⟩
    right
    refine ⟨i-h, ⟨by omega, ?_⟩, by omega⟩
    rw [← U_add, Nat.add_sub_of_le (by omega)]
    exact ho
  · rintro (⟨hi,ho⟩ | ⟨j, ⟨hj,ho⟩, rfl⟩)
    · exact ⟨by omega,ho⟩
    · exact ⟨by omega,by rw [U_add]; exact ho⟩

open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch in
private theorem cardAppend138 (h L x : ℕ) :
    (words (h+L) x).card = (words h x).card + (words L (U h x)).card := by
  have hd : Disjoint (words h x) ((words L (U h x)).image (fun i => h+i)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hij
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hij
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  rw [append138, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]

open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch SparseProof in
private theorem count138 (t b v : ℕ) (ht : 2 ≤ t) (hb : SparseProof.VV t b)
    (S : Finset ℕ) (hs : ∀ y ∈ S, Nat.log 3 y ≤ t + v) :
    (((Esythium.ScaleProfilePrimitives.I (SparseProof.JJ t)).filter
      (fun x => x % (2 ^ SparseProof.hh t) = b ∧
        Esythium.ScaleProfilePrimitives.U (SparseProof.JJ t) x ∈ S)).card) ≤
      (v+1) * (3 ^ (t+1)) ^ v := by
  let h := hh t
  let L := 3 ^ (t+1)
  have hJ : JJ t = h + L := J_eq t ht
  have hz (x : ℕ) : ∃ z, z ∈ I L ∧ words L z = words L (U h x) :=
    (Conjectures.Collatz.ReturnWord L (words L (U h x)) (Finset.filter_subset _ _)).exists
  choose z hzI hzw using hz
  refine le_trans ?_ (CensusTwoRowsProof.pow_low_bound L v (by unfold L; positivity))
  apply Finset.card_le_card_of_injOn z
  · intro x hx
    obtain ⟨hxI,hxb,hxS⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hzI x,?_⟩
    rw [hzw]
    have hcard : (words (JJ t) x).card ≤ t + v := by
      rcases wordBand hxI with hz' | hp
      · rw [hz'.1]
        exact Nat.zero_le _
      exact (Nat.le_log_of_pow_le (by decide : 1 < 3) hp.2.1.le).trans (hs _ hxS)
    rw [hJ, cardAppend138, prefix138 h x b hxb, show (words h b).card = t from hb.2.2] at hcard
    exact Nat.le_of_add_le_add_left hcard
  · intro x hx y hy hxy
    obtain ⟨hxI,hxb,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyI,hyb,_⟩ := Finset.mem_filter.mp hy
    have he : words (JJ t) x = words (JJ t) y := by
      rw [hJ, append138, append138, prefix138 h x b hxb, prefix138 h y b hyb,
        ← hzw, ← hzw y, hxy]
    have uniq := Conjectures.Collatz.ReturnWord (JJ t) (words (JJ t) x) (Finset.filter_subset _ _)
    exact uniq.unique ⟨hxI,rfl⟩ ⟨hyI,he.symm⟩

theorem Conjectures.Collatz.CensusSyntheticWindow : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let B : (ℕ → Finset ℕ) → ℕ → ℕ → ℕ := fun S t b => ((I (J t)).filter (fun x => x % (2 ^ (h t)) = b ∧ Tn (J t) x ∈ S (J t))).card; let d : (ℕ → Finset ℕ) → ℕ → ℕ := fun S r => (S r).sup (fun y => Nat.log 3 y); let U : ℕ → ℕ → Prop := fun k y => 3 ^ k < y ∧ y < 2 * 3 ^ k ∧ y % 3 ≠ 0; ∀ w : ℝ, 2 < w → ∃ S : ℕ → Finset ℕ, Monotone S ∧ (∀ r : ℕ, d S r ≤ 2 * r ∧ ∀ y ∈ S r, U (Nat.log 3 y) y) ∧ (∃ a : ℝ, 20 / 19 < a ∧ ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ a * Real.log (r : ℝ) ≤ (d S r : ℝ) * Real.log 3) ∧ (∃ N : ℕ, ∀ u : ℕ, N ≤ u → ∃ t : ℕ, u ≤ t ∧ (t : ℝ) ≤ w * (u : ℝ) ∧ ∀ b : ℕ, V t b → Real.log (1 + (B S t b : ℝ)) ≤ (t : ℝ) ^ 2 * Real.log 3 / 19))) := by
  classical
  intro T U I W K J h V B d Z w hw
  obtain ⟨g,hg,hg'⟩ := exists_between (show (2:ℝ) < min 3 w from lt_min (by norm_num) hw)
  obtain ⟨hg3,hgw⟩ := lt_min_iff.mp hg'
  let α := ((40:ℝ)/19 + 20/19*g)/2
  have ha : (40:ℝ)/19 < α := by unfold α; linarith
  have ha' : α < 3 := by unfold α; linarith
  let δ := max 0 (α/g-1)
  have hd : 0 ≤ δ := le_max_left _ _
  have hu : δ < 1/19 := by
    apply max_lt (by norm_num)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith : 0 < g)]
    unfold α
    linarith
  obtain ⟨hmono,hs⟩ := height138 α (by linarith) ha'
  refine ⟨table138 α,hmono,hs,large138 α ha,?_⟩
  obtain ⟨N,hN⟩ := log138 δ hd hu
  obtain ⟨M,hM⟩ := choose138 g w hg hg3 hgw
  refine ⟨max 2 (max N M),fun u huu => ?_⟩
  obtain ⟨t,htu,htw,hpick⟩ := hM u (by omega)
  refine ⟨t,htu,htw,fun b hb => ?_⟩
  let v := ⌊δ * t⌋₊
  apply hN t v _ (by omega) (Nat.floor_le (by positivity))
  refine count138 t b v (by omega) hb (table138 α (9^t)) ?_
  intro y hy
  obtain ⟨k,hk,⟨⟨n,rfl⟩,hle⟩,rfl⟩ := (tableMem138 _ _ _).mp hy
  rw [(sampleBound138 (by linarith : 2 < α) _ hk.1).1]
  have hk' : 4^n ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 9)).mp hle
  have hlow : α ≤ (δ+1)*g :=
    (div_le_iff₀ (by linarith : 0 < g)).mp (by linarith [show α/g-1 ≤ δ from le_max_right _ _])
  have hξ : α * ((4^n : ℕ):ℝ) ≤ (t:ℝ) + δ*t := by
    linarith only [mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (4^n)),
      mul_le_mul_of_nonneg_left (hpick n hk') (by positivity : 0 ≤ δ+1)]
  have hp : 0 < α := by linarith
  have h2 := (Nat.floor_le (by positivity : 0 ≤ α * ((4^n:ℕ):ℝ))).trans hξ
  have h3 : (peak138 α (4^n):ℝ) < ((t + v + 1 : ℕ) : ℝ) := by
    unfold peak138 v
    push_cast
    push_cast at h2
    linarith only [h2,Nat.lt_floor_add_one (δ * (t : ℝ))]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp h3)
