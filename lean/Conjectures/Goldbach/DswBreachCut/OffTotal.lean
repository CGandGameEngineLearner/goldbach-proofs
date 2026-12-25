import Conjectures.Goldbach.DswBreachCut.SquareCells

/- SquareBound -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse

lemma degree_box (hx : x ∈ V F d) : x.natDegree ≤ d := by
  by_cases h : x = 0
  · simp [h]
  exact ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hx)).le

lemma degree_word (w : V F d) : (word w).natDegree = d := by
  have e : word w ∈ M F d := by
    rw [mem_M_iff_sub_X_pow_mem_V,word,add_sub_cancel_left]
    exact w.property
  exact e.2

lemma degree_offset (ha : a.natDegree ≤ d) (w : V F d) :
    (offset a s w).natDegree ≤ d+k := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [degree_word];omega
  exact natDegree_mul_le.trans (Nat.add_le_add ha (degree_box (PP_mem' _ _ _)))

lemma entry_limit (hx : (x-1) ∈ V F n) : x.natDegree ≤ n := by
  have e := natDegree_add_le (x-1) 1
  rw [sub_add_cancel,natDegree_one,max_eq_left (Nat.zero_le _)] at e
  exact e.trans (degree_box hx)

lemma unit_vectors (hg : g.det = 1)
    (hs : (-g 1 0).natDegree ≤ k) (hu : (g 0 0).natDegree ≤ k) (hv : (g 1 1).natDegree ≤ k)
    (ha : a.natDegree ≤ d) (hb : B.natDegree ≤ d) (i j : V F d) (s t : Fin k → F)
    (hc : -g 1 0 ≠ 0) (hn : obstruction g hg a B s t i j ≠ 0) :
    (obstruction g hg a B s t i j).natDegree ≤ 2*(k+(d+k)) := by
  let R := asForm g hg
  have ea : (a*X^k).natDegree ≤ d+k :=
    natDegree_mul_le.trans (Nat.add_le_add ha (natDegree_X_pow k).le)
  have eb : (B*X^k).natDegree ≤ d+k :=
    natDegree_mul_le.trans (Nat.add_le_add hb (natDegree_X_pow k).le)
  have h₁ : (R.u*(a*X^k)+R.S*offset a s i).natDegree ≤ k+(d+k) := by
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hu ea))
      (natDegree_mul_le.trans (Nat.add_le_add hs (degree_offset ha i))))
  have h₂ : (R.v*(B*X^k)+R.S*(-offset B t j)).natDegree ≤ k+(d+k) := by
    refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hv eb))
      (natDegree_mul_le.trans (Nat.add_le_add hs ?_)))
    rw [natDegree_neg]
    exact degree_offset hb j
  apply le_trans (natDegree_le_of_dvd (dvd_mul_left _ R.S) (mul_ne_zero hc hn))
  rw [obstruction,← R.product,two_mul]
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂))
    (natDegree_mul_le.trans (Nat.add_le_add (by omega) (by omega))))

variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

omit [Fintype F] in
lemma det_diagonal {p : Location L k r d} (hc : (baseC p.1).val = 0) :
    detAt a B p = (B*word p.2.2.1 - a*word p.2.2.2)*X^k := by
  obtain ⟨hg,hs⟩ := base_zero hc
  unfold detAt obstruction
  simp only [Form.value,asForm,hg,Matrix.one_apply,Fin.isValue,ite_true,one_ne_zero,zero_ne_one,ite_false,
    offset,hs]
  ring

omit [Fintype F] in
lemma det_limit (ha : a.natDegree ≤ d) (hb : B.natDegree ≤ d)
    {p : Location L k r d} (hp : Regular a B p) :
    (detAt a B p).natDegree ≤ 2*(k+(d+k)) := by
  have he := sg_prop p.1.2
  have hc := degree_box he.2.2.1
  by_cases h₀ : (baseC p.1).val = 0
  · rw [det_diagonal h₀]
    refine natDegree_mul_le.trans (le_trans (Nat.add_le_add ((natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans (Nat.add_le_add hb (degree_word _).le))
      (natDegree_mul_le.trans (Nat.add_le_add ha (degree_word _).le))))
      (natDegree_X_pow k).le) ?_)
    omega
  have hl := link_degs h₀ ((fits_link h₀ he.1).mp he.2.2).2
  exact unit_vectors _ hc ((entry_limit hl.2).trans hc) ((entry_limit hl.1).trans hc)
    ha hb _ _ _ _ h₀ hp


theorem fixed_bound (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hk : k ≤ d)
    (S : Finset (Location L k r d)) {c : V F k} (h₀ : ∀ p ∈ S, baseC p.1 = c) (hm : m ≤ d+1)
    (hτ : lossAt F (2*(k+(d+k))) K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m, ordinary z T D a.val b.val S) ≤
      K^4 * Fintype.card F^(d+(d-k)+2*m) := by
  refine ordinary_sum ht hd hr hk S h₀ hm (hτ _ (monic_X_pow k).ne_zero
    (by rw [natDegree_X_pow];omega)) ?_ ?_
  · intro a ha
    have he := freq_degree ha
    exact hτ _ (mem_filter.mp ha).2 (by omega)
  intro a ha b hb p _ hp
  have he := freq_degree ha
  have he' := freq_degree hb
  exact hτ _ hp (det_limit (by omega) (by omega) hp)

lemma ordinary_split (S : Finset (Location L k r d)) (z : ℕ) (T : Finset F[X]) (D a B : F[X]) :
    ordinary z T D a B S = ∑ c : V F k, ordinary z T D a B (S.filter fun p => baseC p.1 = c) := by
  unfold ordinary
  rw [← sum_fiberwise (S.filter (Regular a B)) (fun p => baseC p.1)]
  refine sum_congr rfl fun c _ => sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,and_left_comm,and_comm]

theorem finite_bound (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hk : k ≤ d)
    (S : Finset (Location L k r d)) (hm : m ≤ d+1)
    (hτ : lossAt F (2*(k+(d+k))) K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m, ordinary z T D a.val b.val S) ≤
      K^4 * Fintype.card F^(2*d+2*m) := by
  simp_rw [ordinary_split S]
  simp_rw [sum_comm (s := frequencies F m) (t := (univ : Finset (V F k)))]
  apply (sum_le_sum (s := univ) (fun c _ =>
    fixed_bound ht hd hr hk (S.filter fun p => baseC p.1 = c)
      (fun _ hp => (mem_filter.mp hp).2) hm hτ)).trans_eq
  rw [sum_const,smul_eq_mul,card_univ,card_V,mul_left_comm,← pow_add]
  congr 2
  omega

def tailSquares (z H m : ℕ) (T : Finset F[X]) (D : F[X]) (S : Finset (Location L k r d)) : ℝ :=
  ∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m,
    ∑ p ∈ S.filter (Regular a.val b.val),
      board z H d T D p.1.2.val p.1.1.1 p.1.1.2
        (b := m+r) (r := r)
        (⟨a.val,by rw [Nat.add_sub_cancel];exact a.property⟩,p.2.1.1)
        (⟨b.val,by rw [Nat.add_sub_cancel];exact b.property⟩,p.2.1.2)
        (some p.2.2.1) (some p.2.2.2) ^ 2

lemma tailSquares_eq (z H m : ℕ) (T : Finset F[X]) (D : F[X]) (S : Finset (Location L k r d)) :
    tailSquares z H m T D S =
      ((∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m, ordinary z T D a.val b.val S : ℕ):ℝ) *
      (Fintype.card F:ℝ)^(4*H) := by
  simp only [tailSquares,board_cell,countAt,ordinary,Nat.cast_sum,Nat.cast_pow,sum_mul,
    mul_pow,← pow_mul,show (H+H)*2 = 4*H by omega]

theorem tailSquares_le (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hh : H ≤ z)
    (hf : f = 2*z+k) (he : f+2*r+1 = z+H+b) (hb : r ≤ b)
    (S : Finset (Location L k r (z+r+k-H)))
    (hτ : lossAt F (2*(k+(z+r+k-H+k))) K)
    (hM : k+b ≤ 2*z+m) :
    tailSquares z H (b-r) T D S ≤
      (K:ℝ)^4 * (Fintype.card F:ℝ)^(2*z+f+2*H+b+m) := by
  rw [tailSquares_eq]
  have h := finite_bound (m := b-r) ht hd hr (by omega) S (by omega) hτ
  have h' : ((∑ a ∈ frequencies F (b-r), ∑ b' ∈ frequencies F (b-r),
      ordinary z T D a.val b'.val S : ℕ):ℝ) ≤
      (K:ℝ)^4 * (Fintype.card F:ℝ)^(2*(z+r+k-H)+2*(b-r)) := by exact_mod_cast h
  apply (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (Fintype.card F:ℝ)^(4*H))).trans
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (Nat.one_le_cast.mpr Fintype.card_pos) (by omega)) (by positivity)

end DswBreach.Cells
end
end

/- Proportional -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def exactMatches (L : F[X]) (k r d z : ℕ) (T : Finset F[X]) (D a B : F[X]) :=
  (locations L k r d).filter fun p =>
    (baseC p.1).val = 0 ∧ detAt a B p = 0 ∧ (countAt z T D a B p).Nonempty

lemma exact_product {p : Location L k r d} (hp : p ∈ exactMatches L k r d z T D a B) :
    B*word p.2.2.1 = a*word p.2.2.2 := by
  obtain ⟨hc,hp,_⟩ := (mem_filter.mp hp).2
  rw [det_diagonal hc,mul_eq_zero] at hp
  exact sub_eq_zero.mp (hp.resolve_right (monic_X_pow k).ne_zero)

lemma supporting {p : Location L k r d} (hp : p ∈ exactMatches L k r d z T D a B) :
    Supports z T D a B 1 p :=
  ⟨(mem_filter.mp hp).2.2.2,one_dvd _⟩

lemma exact_fibre (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (B : F[X]) (i : V F d) :
    ((exactMatches L k r d z T D a B).filter (fun p => p.2.2.1 = i)).card ≤
      if a ∣ B*word i then Fintype.card F ^ ell a k else 0 := by
  by_cases h : a ∣ B*word i
  · rw [ite_eq_left h]
    apply le_trans _ (low_count a k i)
    refine card_le_card_of_injOn (fun p => p.1.1.1) ?_ ?_
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      rw [← h₂]
      exact mem_filter.mpr ⟨mem_univ _,(support_low ht (supporting h₁)).1⟩
    intro p hp q hq hs
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    have hc : baseC p.1 = baseC q.1 :=
      Subtype.ext ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm)
    have hi := ep.trans eq.symm
    refine labels_determine ht hd hr (supporting hp) (supporting hq) (base_equal hc hs) hi ?_
    have hu := exact_product hp
    rw [hi,exact_product hq] at hu
    exact Subtype.ext (add_left_cancel (mul_left_cancel₀ ha hu.symm))
  rw [ite_eq_right h,nonpos_iff_eq_zero,card_eq_zero]
  refine eq_empty_of_forall_notMem fun p hp => h ?_
  obtain ⟨hp,hi⟩ := mem_filter.mp hp
  rw [← hi]
  exact ⟨_,exact_product hp⟩

lemma product_count (ha : a ≠ 0) (hm : a.natDegree ≤ m) (i : V F d) :
    ((frequencies F m).filter fun b => a ∣ b.val*word i).card ≤
      ∑ G ∈ monicDivisors (normalize a),
        if G ∣ word i then Fintype.card F^(m-a.natDegree+G.natDegree) else 0 := by
  let N := normalize a
  have hn : N.Monic := monic_normalize ha
  let G := common N (word i) (word i)
  have hg : G ∈ divisors3 N (word i) (word i) := common_mem hn _ _
  obtain ⟨hg',hi,_⟩ := mem_filter.mp hg
  apply le_trans _ (single_le_sum (f := fun G : F[X] =>
    if G ∣ word i then Fintype.card F^(m-a.natDegree+G.natDegree) else 0)
    (fun _ _ => Nat.zero_le _) hg')
  rw [ite_eq_left hi]
  obtain ⟨hM,hN,_⟩ := div_monic_of_mem_monicDivisors hn hg'
  have hG := ((mem_monicDivisors_iff hn.ne_zero).mp hg').1
  have ht : G.natDegree + (N/G).natDegree = a.natDegree := by
    rw [← hG.natDegree_mul hM,hN]
    exact natDegree_normalize
  rw [show m-a.natDegree+G.natDegree = m-(N/G).natDegree by omega]
  apply le_trans _ (multiple_count hM (by omega) (frequencies F m))
  refine card_le_card fun b hb => ?_
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  rw [mul_comm] at hb'
  have h₁ := (normalize_associated a).dvd_iff_dvd_left.mpr hb'
  exact mem_filter.mpr ⟨hb,common_class hn h₁ h₁⟩


lemma product_total (ha : a ≠ 0) (hm : a.natDegree ≤ m) (hd : a.natDegree ≤ d) :
    (∑ i : V F d, ((frequencies F m).filter fun b => a ∣ b.val*word i).card) ≤
      (monicDivisors (normalize a)).card * Fintype.card F^(d+(m-a.natDegree)) := by
  apply (sum_le_sum (fun i _ => product_count ha hm i)).trans
  rw [sum_comm]
  refine sum_le_card_nsmul _ _ _ fun G hG => ?_
  obtain ⟨hg,he⟩ := (mem_monicDivisors_iff (monic_normalize ha).ne_zero).mp hG
  have h := natDegree_le_of_dvd he (monic_normalize ha).ne_zero
  rw [natDegree_normalize] at h
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (label_count hg (h.trans hd))).trans_eq
  rw [← pow_add,show d-G.natDegree+(m-a.natDegree+G.natDegree) = d+(m-a.natDegree) by omega]

lemma first_total (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hm : a.natDegree ≤ m) (hd' : a.natDegree ≤ d)
    (L : F[X]) (k : ℕ) :
    (∑ b ∈ frequencies F m, (exactMatches L k r d z T D a b.val).card) ≤
      (monicDivisors (normalize a)).card * Fintype.card F^(d+(m-a.natDegree)) *
        Fintype.card F^ell a k := by
  have h (b : V F m) : (exactMatches L k r d z T D a b.val).card ≤
      ∑ i : V F d, if a ∣ b.val*word i then Fintype.card F^ell a k else 0 := by
    have hc := sum_card_fiberwise_eq_card_filter (exactMatches L k r d z T D a b.val)
      univ (fun p => p.2.2.1)
    simp only [mem_univ,filter_true] at hc
    rw [← hc]
    exact sum_le_sum fun i _ => exact_fibre ht hd hr ha b.val i
  apply (sum_le_sum (fun b _ => h b)).trans
  rw [sum_comm]
  apply le_trans _ (Nat.mul_le_mul_right _ (product_total ha hm hd'))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]


lemma layer_ell (k n : ℕ) (hn : n < m) :
    (∑ a ∈ (frequencies F m).filter (fun a => a.val.natDegree = n), Fintype.card F^ell a.val k) ≤
      (monicDivisors ((X:F[X])^k)).card * Fintype.card F^(n+1) := by
  let f : V F (n+1) → V F m := fun x => ⟨x.val,LT_mono hn x.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun v : V F m => v.val) h)
  apply le_trans _ (sum_ell F k (n+1))
  change _ ≤ ∑ a ∈ frequencies F (n+1), Fintype.card F^ell (f a).val k
  apply le_trans (b := ∑ a ∈ (frequencies F (n+1)).image f, Fintype.card F^ell a.val k)
  swap
  · rw [sum_image hi.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  have hne := (mem_filter.mp h₁).2
  have h : a.val ∈ V F (n+1) := by
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hne,h₂];omega
  exact mem_image.mpr ⟨⟨_,h⟩,mem_filter.mpr ⟨mem_univ _,hne⟩,rfl⟩

lemma weighted_ell (F : Type) [Field F] [Fintype F] (k d m : ℕ) :
    (∑ a ∈ frequencies F m, Fintype.card F^(d+(m-a.val.natDegree)) *
      Fintype.card F^ell a.val k) ≤
      m * ((monicDivisors ((X:F[X])^k)).card * Fintype.card F^(d+m+1)) := by
  have h : Set.MapsTo (fun a : V F m => a.val.natDegree)
      (frequencies F m) (range m) := fun _ ha => mem_range.mpr (freq_degree ha)
  rw [← sum_fiberwise_of_maps_to h]
  apply le_trans (b := (range m).card * ((monicDivisors ((X:F[X])^k)).card * Fintype.card F^(d+m+1)))
  · refine sum_le_card_nsmul _ _ _ ?_
    intro n hn
    have h' := mem_range.mp hn
    have he := layer_ell (F := F) k n h'
    apply le_trans (b := Fintype.card F^(d+(m-n))*∑ a ∈ (frequencies F m).filter
      (fun a => a.val.natDegree = n), Fintype.card F^ell a.val k)
    · rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [(mem_filter.mp ha).2]
    apply (Nat.mul_le_mul_left _ he).trans_eq
    rw [mul_left_comm,← pow_add,show d+(m-n)+(n+1) = d+m+1 by omega]
  rw [card_range]

theorem exact_total (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hm : m ≤ d+1) (L : F[X]) (k : ℕ)
    (hτ : ∀ a ∈ frequencies F m, (monicDivisors (normalize a.val)).card ≤ K)
    (hx : (monicDivisors ((X:F[X])^k)).card ≤ K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m,
      (exactMatches L k r d z T D a.val b.val).card) ≤
      m*K^2 * Fintype.card F^(d+m+1) := by
  have h (a : V F m) (ha : a ∈ frequencies F m) := first_total (z := z) ht hd hr (mem_filter.mp ha).2
    (freq_degree ha).le (show a.val.natDegree ≤ d by have := freq_degree ha; omega) L k
  apply (sum_le_sum h).trans
  apply le_trans (b := K * ∑ a ∈ frequencies F m,
    Fintype.card F^(d+(m-a.val.natDegree))*Fintype.card F^ell a.val k)
  · rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (hτ a ha)
  apply (Nat.mul_le_mul_left _ ((weighted_ell F k d m).trans
    (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hx)))).trans_eq
  ring

end DswBreach.Cells
end
end

/- CellMass -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

lemma monic_multiples (ht : ∀ P ∈ T, P ∈ M F z) (hg : G.Monic) (hle : G.natDegree ≤ z) :
    (T.filter fun P => G ∣ P).card ≤ Fintype.card F^(z-G.natDegree) := by
  let f : F[X] → V F z := fun P =>
    if h : P ∈ T then ⟨P-X^z,(mem_M_iff_sub_X_pow_mem_V F).mp (ht P h)⟩ else 0
  have hf (P : F[X]) (hP : P ∈ T) : (f P).val = P-X^z := by simp [f,hP]
  refine same_res_card hg hle f ?_ ?_
  · intro P hp Q hq he
    have h := congrArg Subtype.val he
    rw [hf P (mem_filter.mp hp).1,hf Q (mem_filter.mp hq).1] at h
    exact sub_left_injective h
  intro P hp Q hq
  rw [hf P (mem_filter.mp hp).1,hf Q (mem_filter.mp hq).1,sub_sub_sub_cancel_right]
  exact dvd_sub (mem_filter.mp hp).2 (mem_filter.mp hq).2

lemma common_average (ht : ∀ P ∈ T, P ∈ M F z) (ha : a ≠ 0) (B : F[X]) :
    (∑ P ∈ T, Fintype.card F^(common P a B).natDegree) ≤
      (monicDivisors (normalize a)).card * Fintype.card F^z := by
  let R := monicDivisors (normalize a)
  have h (P : F[X]) (hp : P ∈ T) : Fintype.card F^(common P a B).natDegree ≤
      ∑ G ∈ R, if G ∣ P then Fintype.card F^G.natDegree else 0 := by
    have hp' := (ht _ hp).1
    obtain ⟨hg,hd,he,_⟩ := (mem_divisors3 hp'.ne_zero).mp (common_mem hp' a B)
    have hh : common P a B ∈ R := (mem_monicDivisors_iff (monic_normalize ha).ne_zero).mpr
      ⟨hg,(normalize_associated _).dvd_iff_dvd_right.mpr he⟩
    apply le_trans _ (single_le_sum (f := fun G : F[X] =>
      if G ∣ P then Fintype.card F^G.natDegree else 0) (fun _ _ => Nat.zero_le _) hh)
    rw [ite_eq_left hd]
  apply (sum_le_sum h).trans
  rw [sum_comm]
  refine sum_le_card_nsmul _ _ _ fun G hG => ?_
  have hg := ((mem_monicDivisors_iff (monic_normalize ha).ne_zero).mp hG).1
  by_cases hle : G.natDegree ≤ z
  · rw [← sum_filter,sum_const,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ (monic_multiples ht hg hle)).trans_eq
    rw [← pow_add,Nat.sub_add_cancel hle]
  refine le_trans (sum_eq_zero ?_).le (Nat.zero_le _)
  intro P hp
  exact ite_eq_right fun he => hle ((natDegree_le_of_dvd he (ht _ hp).1.ne_zero).trans_eq (ht _ hp).2)


lemma cell_mass (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hg : g.det = 1) (ha : a ≠ 0) (i j : V F d) :
    (cell z T D g a μ B ν s t i j).card ≤
      (monicDivisors (normalize a)).card * Fintype.card F^z := by
  have h := sum_card_fiberwise_eq_card_filter (cell z T D g a μ B ν s t i j) T Prod.fst
  rw [filter_true_of_mem (p := fun e => e.1 ∈ T) (fun e he => (member.mp he).1)] at h
  rw [← h]
  apply le_trans _ (common_average (fun P hp => (ht P hp).1) ha B)
  exact sum_le_sum fun P hp => slice_bound (T := T) (s := s) (t := t)
    (i := i) (j := j) (a := a) (μ := μ) (B := B) (ν := ν) (ht P hp).1 (ht P hp).2 hg

end DswBreach.Cells
end
end

/- CellRow -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def choices (D a μ : F[X]) (s : Fin k → F) (d : ℕ) :=
  (univ : Finset (V F d)).filter fun i => D*X^k ∣ offset a s i - μ*X^k

lemma choices_le (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d) (a μ : F[X])
    (s : Fin k → F) :
    (choices D a μ s d).card ≤ Fintype.card F^(d-(r+k)) := by
  have hn : (D*X^k).natDegree = r+k := by rw [hd.natDegree_mul (monic_X_pow k),hr,natDegree_X_pow]
  refine (same_res_card (hd.mul (monic_X_pow k)) (hn.le.trans hle)
    id (Function.injective_id.injOn) ?_).trans_eq (by rw [hn])
  intro i hi j hj
  simpa [offset,word] using dvd_sub (mem_filter.mp hi).2 (mem_filter.mp hj).2

abbrev PairLabels (F : Type) [Field F] (d : ℕ) := V F d × V F d

def loc (p : Frame L k) (u : V F r × V F r) (v : PairLabels F d) : Location L k r d :=
  (p,u,v)

def selected (z d : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Frame L k)
    (u : V F r × V F r) (e : Prop → Prop) : Finset (PairLabels F d) :=
  univ.filter fun v =>
    e (detAt a B (loc p u v) = 0) ∧ (countAt z T D a B (loc p u v)).Nonempty

lemma selected_choices (ht : ∀ P ∈ T, IsCoprime P D)
    {p : Frame L k} {u : V F r × V F r} {e : Prop → Prop}
    {v : PairLabels F d} (hv : v ∈ selected z d T D a B p u e) :
    v.1 ∈ choices D a u.1.val p.1.1 d ∧ v.2 ∈ choices D B u.2.val p.1.2 d := by
  obtain ⟨w,hw⟩ := (mem_filter.mp hv).2.2
  obtain ⟨h₁,_,h₃,h₄⟩ := member.mp hw
  exact ⟨mem_filter.mpr ⟨mem_univ _,((reaches_iff (ht _ h₁)).mp h₃).2⟩,
    mem_filter.mpr ⟨mem_univ _,((reaches_iff (ht _ h₁)).mp h₄).2⟩⟩

lemma selected_bound (ht : ∀ P ∈ T, IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d)
    (a B : F[X]) (p : Frame L k) (u : V F r × V F r) (e : Prop → Prop) :
    (selected z d T D a B p u e).card ≤ Fintype.card F^(2*(d-(r+k))) := by
  rw [two_mul,pow_add]
  apply le_trans (b := ((choices D a u.1.val p.1.1 d) ×ˢ (choices D B u.2.val p.1.2 d)).card)
  · exact card_le_card fun _ hv => mem_product.mpr (selected_choices ht hv)
  rw [card_product]
  exact Nat.mul_le_mul (choices_le hd hr hle _ _ _) (choices_le hd hr hle _ _ _)

lemma selected_exact (ht : ∀ P ∈ T, IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d)
    (ha : a ≠ 0) (B : F[X]) {p : Frame L k} (hc : (baseC p).val = 0)
    (u : V F r × V F r) :
    (selected z d T D a B p u id).card ≤ Fintype.card F^(d-(r+k)) := by
  apply le_trans _ (choices_le hd hr hle a u.1.val p.1.1)
  refine card_le_card_of_injOn Prod.fst (fun v hv => (selected_choices ht hv).1) ?_
  have h (v : PairLabels F d) (hv : v ∈ selected z d T D a B p u id) :
      B*word v.1 = a*word v.2 := by
    have he : detAt a B (loc p u v) = 0 := (mem_filter.mp hv).2.1
    rw [det_diagonal hc] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (monic_X_pow k).ne_zero)
  intro v hv w hw he
  refine Prod.ext he (Subtype.ext ?_)
  have hh := h v hv
  rw [he,h w hw] at hh
  exact add_left_cancel (mul_left_cancel₀ ha hh.symm)

lemma cs_nat {ι : Type} (S : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ S, f i)^2 ≤ S.card * ∑ i ∈ S, (f i)^2 := by
  have h : (∑ i ∈ S, (f i:ℝ))^2 ≤ (S.card:ℝ) * ∑ i ∈ S, (f i:ℝ)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => (f i:ℝ))
  exact_mod_cast h


def frameZero (L : F[X]) (k : ℕ) := (frames L k).filter fun p => (baseC p).val = 0
def zeroLocations (L : F[X]) (k r d : ℕ) : Finset (Location L k r d) := frameZero L k ×ˢ univ

def raw (z d : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Frame L k)
    (u : V F r × V F r) (e : Prop → Prop) :=
  ∑ v ∈ selected z d T D a B p u e, (countAt z T D a B (loc p u v)).card

def diagonal (z d k r : ℕ) (L : F[X]) (T : Finset F[X]) (D a B : F[X]) (e : Prop → Prop) :=
  ∑ p ∈ frameZero L k, ∑ u : V F r × V F r, raw z d T D a B p u e ^ 2

lemma exact_row (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d)
    (ha : a ≠ 0) (hτ : (monicDivisors (normalize a)).card ≤ K) (B : F[X])
    {p : Frame L k} (hc : (baseC p).val = 0) (u : V F r × V F r) :
    raw z d T D a B p u id ^ 2 ≤
      (Fintype.card F^(d-(r+k)) * (K*Fintype.card F^z)^2) *
        (selected z d T D a B p u id).card := by
  unfold raw
  apply (cs_nat _ _).trans
  rw [mul_assoc, mul_comm (_^2)]
  refine Nat.mul_le_mul (selected_exact (fun P hp => (ht P hp).2) hd hr hle ha B hc u) ?_
  refine sum_le_card_nsmul _ _ _ fun v _ => Nat.pow_le_pow_left ?_ 2
  exact (cell_mass (B := B) (s := p.1.1) (t := p.1.2) (μ := u.1.val) (ν := u.2.val)
    ht p.2.2.1 ha v.1 v.2).trans (Nat.mul_le_mul_right _ hτ)

lemma union_filter {α β γ : Type} [Fintype β] [Fintype γ]
    (S : Finset α) (H : α → Prop) (P : α → β → γ → Prop)
    (f : α × β × γ → ℕ) :
    (∑ a ∈ S.filter H, ∑ b, ∑ c ∈ univ.filter (P a b), f (a,b,c)) =
    ∑ x ∈ (S ×ˢ univ).filter (fun x => H x.1 ∧ P x.1 x.2.1 x.2.2), f x := by
  rw [sum_filter,sum_filter,sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : H a
  · simp only [ha,true_and,ite_true,Fintype.sum_prod_type,sum_filter]
  simp [ha]

lemma same_filter {α : Type} {s : Finset α} {p q : α → Prop} {u : DecidablePred p}
    {v : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    @Finset.filter α p u s = @Finset.filter α q v s := by
  have e : p = q := funext fun x => propext (h x)
  subst q
  rw [Subsingleton.elim u v]

lemma exact_card_sum (L D a B : F[X]) (T : Finset F[X]) (k r d z : ℕ) :
    (∑ p ∈ frameZero L k, ∑ u : V F r × V F r, (selected z d T D a B p u id).card) =
      (exactMatches L k r d z T D a B).card := by
  simp only [card_eq_sum_ones]
  convert union_filter (frames L k) (fun p => (baseC p).val = 0)
    (fun (p : Frame L k) (u : V F r × V F r) (v : PairLabels F d) =>
      detAt a B (loc p u v) = 0 ∧ (countAt z T D a B (loc p u v)).Nonempty) (fun _ => 1) using 1
  · refine sum_congr ?_ fun p _ => sum_congr rfl fun u _ => sum_congr ?_ (fun _ _ => rfl)
    · unfold frameZero
      apply same_filter
      exact fun _ => Iff.rfl
    unfold selected
    apply same_filter
    exact fun _ => Iff.rfl
  refine sum_congr ?_ (fun _ _ => rfl)
  unfold exactMatches locations
  apply same_filter
  exact fun _ => Iff.rfl

theorem exact_diagonal (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d)
    (ha : a ≠ 0) (hτ : (monicDivisors (normalize a)).card ≤ K) (B L : F[X]) :
    diagonal z d k r L T D a B id ≤
      Fintype.card F^(d-(r+k)) * (K*Fintype.card F^z)^2 *
        (exactMatches L k r d z T D a B).card := by
  rw [← exact_card_sum,diagonal,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum]
  exact sum_le_sum fun u _ => exact_row ht hd hr hle ha hτ B (mem_filter.mp hp).2 u

end DswBreach.Cells
end
end

/- DiagonalSum -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

lemma selected_active {a B : F[X]} {p : Frame L k} {u : V F r × V F r} {v : PairLabels F d}
    {e : Prop → Prop} (h : v ∈ selected z d T D a B p u e) :
    e (detAt a B (loc p u v) = 0) := (mem_filter.mp h).2.1

lemma other_row (ht : ∀ P ∈ T, IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d)
    (a B : F[X]) (p : Frame L k) (u : V F r × V F r) :
    raw z d T D a B p u Not ^ 2 ≤
      Fintype.card F^(2*(d-(r+k))) *
      ∑ v : PairLabels F d, if Regular a B (loc p u v)
        then (countAt z T D a B (loc p u v)).card^2 else 0 := by
  unfold raw
  apply (cs_nat _ _).trans
  refine Nat.mul_le_mul (selected_bound ht hd hr hle a B p u Not) ?_
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  exact fun v hv => mem_filter.mpr ⟨mem_univ _,selected_active hv⟩

lemma other_diagonal (ht : ∀ P ∈ T, IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d)
    (a B L : F[X]) :
    diagonal z d k r L T D a B Not ≤
      Fintype.card F^(2*(d-(r+k))) * ordinary z T D a B (zeroLocations L k r d) := by
  rw [diagonal,ordinary,zeroLocations,sum_filter,sum_product,mul_sum]
  refine sum_le_sum fun p _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type,mul_sum]
  exact sum_le_sum fun u _ => other_row (z := z) ht hd hr hle a B p u


open FruitG1.Collapse
theorem exact_sq (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d)
    (hm : m ≤ d+1) (L : F[X]) (hτ : lossAt F (2*(k+(d+k))) K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m,
      diagonal z d k r L T D a.val b.val id) ≤
      m*K^4 * Fintype.card F^((d-(r+k))+2*z+(d+m+1)) := by
  have hb (a : V F m) (ha : a ∈ frequencies F m) :
      (monicDivisors (normalize a.val)).card ≤ K :=
    hτ _ (monic_normalize (mem_filter.mp ha).2).ne_zero
      (by rw [natDegree_normalize]; have := freq_degree ha; omega)
  have hx := hτ _ (monic_X_pow k).ne_zero (by rw [natDegree_X_pow];omega)
  have he := exact_total (z := z) (fun P hP => (ht P hP).2) hd hr hm L k hb hx
  apply (sum_le_sum fun a ha => sum_le_sum fun b _ => exact_diagonal ht hd hr hle
    (mem_filter.mp ha).2 (hb a ha) b.val L).trans
  simp only [← mul_sum]
  apply (Nat.mul_le_mul_left _ he).trans_eq
  rw [pow_add _ _ (d+m+1),pow_add _ _ (2*z),pow_mul' _ 2 z]
  ring


theorem other_sq (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hle : r+k ≤ d)
    (hm : m ≤ d+1) (L : F[X]) (hτ : lossAt F (2*(k+(d+k))) K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m,
      diagonal z d k r L T D a.val b.val Not) ≤
      K^4 * Fintype.card F^(2*(d-(r+k))+(d+(d-k)+2*m)) := by
  have hc (p : Location L k r d) (hp : p ∈ zeroLocations L k r d) :
      baseC p.1 = (0 : V F k) := Subtype.ext (mem_filter.mp (mem_product.mp hp).1).2
  have he := fixed_bound ht hd hr (show k ≤ d by omega) _ hc hm hτ
  apply (sum_le_sum fun a _ => sum_le_sum fun b _ =>
    other_diagonal (z := z) (fun P hP => (ht P hP).2) hd hr hle a.val b.val L).trans
  simp only [← mul_sum]
  apply (Nat.mul_le_mul_left _ he).trans_eq
  rw [mul_left_comm,← pow_add]

end DswBreach.Cells
end
end

/- Marginal -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

lemma event_info {p : Event F z} (hp : p ∈ events z T g) :
    p.1 ∈ T ∧ Arrow p.1 g p.2.1.val p.2.2.val :=
  ⟨(mem_product.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩

def Distinct (U : Finset (Event F z)) (π : Event F z → V F z) :=
  ∀ x ∈ U, ∀ y ∈ U, x.1 = y.1 → π x = π y → x = y

lemma distinct_left (ht : ∀ P ∈ T, P ∈ M F z) (hg : g.det = 1) :
    Distinct (events z T g) (fun p => p.2.1) := by
  intro x hx y hy he hi
  obtain ⟨h₁,hx'⟩ := event_info hx
  have hy' := (event_info hy).2
  change x.2.1 = y.2.1 at hi
  rw [← he,← hi] at hy'
  exact Prod.ext he (Prod.ext hi (transport_inj (ht _ h₁) hg hx' hy'))

lemma distinct_right (ht : ∀ P ∈ T, P ∈ M F z) (hg : g.det = 1) :
    Distinct (events z T g) (fun p => p.2.2) := by
  intro x hx y hy he hi
  obtain ⟨h₁,hx'⟩ := event_info hx
  have hy' := (event_info hy).2
  change x.2.2 = y.2.2 at hi
  rw [← he,← hi] at hy'
  have hd : g.adjugate.det = 1 := by rw [Matrix.det_adjugate,hg,one_pow]
  exact Prod.ext he (Prod.ext (transport_inj (ht _ h₁) hd hx'.rev hy'.rev) hi)

lemma size_events (ht : ∀ P ∈ T, P ∈ M F z) (hg : g.det = 1) :
    (events z T g).card ≤ Fintype.card F ^ (2*z) := by
  have hn : T.card ≤ Fintype.card F^z := by
    have h := monic_multiples ht monic_one (by simp)
    simpa using h
  rw [two_mul,pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ hn)
  refine fibre_count _ T Prod.fst _ (fun _ hp => (event_info hp).1) ?_
  intro P _
  rw [← card_V,← card_univ]
  refine card_le_card_of_injOn (fun p => p.2.1) (fun _ _ => mem_univ _) ?_
  intro x hx y hy hi
  exact distinct_left ht hg x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hi

def line (z : ℕ) (T : Finset F[X]) (D : F[X]) (g : Mat F[X])
    (π : Event F z → V F z) (a μ : F[X]) (s : Fin k → F) (i : V F d) :=
  (events z T g).filter fun p => Reaches p.1 D a μ (π p).val s i

lemma line_mass (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (ha : a ≠ 0)
    {π : Event F z → V F z} (hi : Distinct (events z T g) π) (i : V F d) :
    (line z T D g π a μ s i).card ≤
      (monicDivisors (normalize a)).card * Fintype.card F^z := by
  let R := line z T D g π a μ s i
  have h := sum_card_fiberwise_eq_card_filter R T Prod.fst
  rw [filter_true_of_mem (s := R) (p := fun p => p.1 ∈ T)
    (fun _ hp => (event_info (mem_filter.mp hp).1).1)] at h
  rw [← h]
  apply le_trans _ (common_average (fun P hp => (ht P hp).1) ha a)
  refine sum_le_sum fun P hp => ?_
  obtain ⟨hm,hc⟩ := ht P hp
  refine class_bound hm (mem_filter.mp (common_mem hm.1 a a)).1 π ?_ ?_
  · intro x hx y hy he
    exact hi _ (mem_filter.mp (mem_filter.mp hx).1).1 _ (mem_filter.mp (mem_filter.mp hy).1).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  intro x hx y hy
  have hx' := (mem_filter.mp (mem_filter.mp hx).1).2
  have hy' := (mem_filter.mp (mem_filter.mp hy).1).2
  rw [(mem_filter.mp hx).2] at hx'
  rw [(mem_filter.mp hy).2] at hy'
  have hh := reaches_diff hc hx' hy'
  exact common_class hm.1 hh hh


def side (D a μ : F[X]) (H : ℕ) (π : Event F z → V F z) (s : Fin k → F)
    (p : Event F z) (i : V F d) :=
  markWeight H p.1 D a μ (π p).val s i

lemma marginal_card (T : Finset F[X]) (D a μ : F[X]) (H : ℕ)
    (g : Mat F[X]) (π : Event F z → V F z) (s : Fin k → F) (i : V F d) :
    Table.marginal (events z T g) (side D a μ H π s) i =
      ((line z T D g π a μ s i).card:ℝ) * (Fintype.card F:ℝ)^H := by
  rw [Table.marginal,← nsmul_eq_mul,← sum_const,line,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  unfold Reaches side markWeight
  split_ifs <;> rfl

lemma sides_upper (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (ha : a ≠ 0)
    {π : Event F z → V F z} (hi : Distinct (events z T g) π)
    (hτ : (monicDivisors (normalize a)).card ≤ K) (hd : D.Monic) (hr : D.natDegree = r)
    (hle : H ≤ z) (s : Fin k → F) (μ : F[X]) :
    (∑ i : V F (z+r+k-H), Table.marginal (events z T g) (side D a μ H π s) i) ≤
      (K:ℝ) * (Fintype.card F:ℝ)^(2*z) := by
  simp_rw [marginal_card]
  rw [← sum_mul]
  let U := choices D a μ s (z+r+k-H)
  have hs (i : V F (z+r+k-H)) (h : i ∉ U) : (line z T D g π a μ s i).card = 0 := by
    rw [card_eq_zero]
    refine eq_empty_of_forall_notMem fun x hx => h ?_
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,((reaches_iff (ht _ (event_info hx).1).2).mp he).2⟩
  have he : (∑ i : V F (z+r+k-H), (line z T D g π a μ s i).card) ≤
      (Fintype.card F)^(z-H) * (K*Fintype.card F^z) := by
    rw [← sum_subset (subset_univ U) (fun i _ h => hs i h)]
    have hb := choices_le hd hr (show r+k ≤ z+r+k-H by omega) a μ s
    rw [show z+r+k-H-(r+k) = z-H by omega] at hb
    exact (sum_le_card_nsmul U _ _ fun i _ =>
      (line_mass (μ := μ) (s := s) ht ha hi i).trans (Nat.mul_le_mul_right _ hτ)).trans
        (Nat.mul_le_mul_right _ hb)
  exact_mod_cast (show (∑ i : V F (z+r+k-H), (line z T D g π a μ s i).card) *
      Fintype.card F ^ H ≤ K*Fintype.card F^(2*z) from by
    apply (Nat.mul_le_mul_right _ he).trans_eq
    rw [mul_left_comm _ K,mul_assoc K,← pow_add,← pow_add,show z-H+z+H = 2*z by omega])

end DswBreach.Cells
end
end

/- BoardNorm -/
section
noncomputable section
open Finset
open scoped Classical
namespace DswBreach.Table
variable {I J Ω : Type} [Fintype I] [Fintype J]

def allBoth (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) :=
  ∑ i : I, ∑ j : J, joint S f g (some i) (some j)

lemma allBoth_eq (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) :
    allBoth S f g = ∑ x ∈ S, (∑ i, f x i)*(∑ j, g x j) := by
  simp only [allBoth,joint,observe,sum_mul,mul_sum]
  simp_rw [sum_comm (s := univ) (t := S)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma board_zero (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) :
    joint S f g none none = allBoth S f g - (∑ i, marginal S f i) -
      (∑ j, marginal S g j) + S.card := by
  rw [allBoth_eq]
  simp only [joint,observe,marginal]
  rw [sum_comm (s := univ) (t := S),sum_comm (s := univ) (t := S)]
  simp only [sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

lemma box_square {C x y z n : ℝ} (hn : n ∈ Set.Icc 0 C)
    (hx : x ∈ Set.Icc 0 C) (hy : y ∈ Set.Icc 0 C) (hz : 0 ≤ z) :
    (z-x-y+n)^2 + z^2 ≤ 10*C^2 + 4*z^2 := by
  obtain ⟨h₁,h₂⟩ := hn
  obtain ⟨h₃,h₄⟩ := hx
  obtain ⟨h₅,h₆⟩ := hy
  have h : (z-x-y+n)^2 ≤ (z+2*C)^2 := by
    rw [sq_le_sq]
    exact le_trans (abs_le.mpr ⟨by linarith,by linarith⟩) (le_abs_self _)
  nlinarith [sq_nonneg (z-2*C)]

lemma loose (S : Finset Ω) (f : Ω → I → ℝ) (g : Ω → J → ℝ) {C : ℝ}
    (hn : (S.card:ℝ) ≤ C) (hf : ∀ x ∈ S, ∀ i, 0 ≤ f x i) (hg : ∀ x ∈ S, ∀ i, 0 ≤ g x i)
    (hx : ∑ i, marginal S f i ≤ C) (hy : ∑ j, marginal S g j ≤ C) :
    pair (joint S f g) (joint S f g) ≤ 10*C^2 + 4*(allBoth S f g)^2 := by
  have h (i : I) (j : J) : 0 ≤ joint S f g (some i) (some j) :=
    sum_nonneg fun x hx => mul_nonneg (hf x hx i) (hg x hx j)
  have hu (i j) : joint S f g (some i) (some j) ≤ allBoth S f g := by
    apply (single_le_sum (s := univ) (f := fun j => joint S f g (some i) (some j))
      (fun j _ => h i j) (mem_univ j)).trans
    exact single_le_sum (f := fun i => ∑ j : J, joint S f g (some i) (some j))
      (fun i _ => sum_nonneg fun j _ => h i j) (mem_univ i)
  have hs : (∑ i : I, ∑ j : J, joint S f g (some i) (some j)^2) ≤ allBoth S f g^2 := by
    rw [sq (allBoth ..)]
    conv_rhs => lhs; unfold allBoth
    simp only [sum_mul,sq]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hu i j) (h i j)
  apply (pair_square _).trans
  rw [board_zero]
  apply (add_le_add le_rfl hs).trans
  exact box_square ⟨by positivity,hn⟩
    ⟨sum_nonneg (fun i _ => sum_nonneg fun x h => hf x h i),hx⟩
    ⟨sum_nonneg (fun i _ => sum_nonneg fun x h => hg x h i),hy⟩
    (sum_nonneg fun i _ => sum_nonneg fun j _ => h i j)

end DswBreach.Table
end
end

/- AtBase -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def aggregate (z H d : ℕ) (T : Finset F[X]) (D : F[X]) (p : Frame L k) (u v : Tag F b r) :=
  ∑ i, ∑ j, board z H d T D p.2.val p.1.1 p.1.2 u v (some i) (some j)

def contribution (z H d : ℕ) (T : Finset F[X]) (D : F[X]) (p : Frame L k) (u v : Tag F b r) :=
  Table.pair (board z H d T D p.2.val p.1.1 p.1.2 u v)
    (board z H d T D p.2.val p.1.1 p.1.2 u v)

lemma loose_bound (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hh : H ≤ z) (hk : 1 ≤ K)
    (hτ : ∀ a ∈ frequencies F (b-r), (monicDivisors (normalize a.val)).card ≤ K)
    (p : Frame L k) {u v : Tag F b r} (hu : u ∈ testSet F b r) (hv : v ∈ testSet F b r) :
    contribution z H (z+r+k-H) T D p u v ≤
      10*((K:ℝ)*(Fintype.card F:ℝ)^(2*z))^2 + 4*(aggregate z H (z+r+k-H) T D p u v)^2 := by
  have hm := fun P h => (ht P h).1
  have hx := (mem_product.mp hu).1
  have hy := (mem_product.mp hv).1
  refine Table.loose (events z T p.2.val) (obsL H D p.1.1 u (d := z+r+k-H))
    (obsR H D p.1.2 v (d := z+r+k-H)) ?_ ?_ ?_ ?_ ?_
  · exact_mod_cast (size_events hm p.2.2.1).trans (Nat.le_mul_of_pos_left _ hk)
  · exact fun _ _ _ => markWeight_pos .. 
  · exact fun _ _ _ => markWeight_pos ..
  · exact sides_upper ht (mem_filter.mp hx).2 (distinct_left hm p.2.2.1) (hτ _ hx)
      hd hr hh p.1.1 u.2.val
  exact sides_upper ht (mem_filter.mp hy).2 (distinct_right hm p.2.2.1) (hτ _ hy)
    hd hr hh p.1.2 v.2.val

lemma raw_eq (z d : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Frame L k)
    (u : V F r × V F r) :
    raw z d T D a B p u id + raw z d T D a B p u Not =
      ∑ v : PairLabels F d, (countAt z T D a B (loc p u v)).card := by
  rw [raw,raw,selected,selected,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : (countAt z T D a B (loc p u v)).Nonempty
  · by_cases he : detAt a B (loc p u v) = 0 <;> simp [he,h]
  simp [not_nonempty_iff_eq_empty.mp h]

lemma aggregate_eq (z H d : ℕ) (T : Finset F[X]) (D : F[X]) (p : Frame L k) (u v : Tag F b r) :
    aggregate z H d T D p u v =
      ((raw z d T D u.1.val v.1.val p (u.2,v.2) id:ℝ) +
      (raw z d T D u.1.val v.1.val p (u.2,v.2) Not:ℝ)) *
        (Fintype.card F:ℝ)^(H+H) := by
  rw [← Nat.cast_add,raw_eq,Fintype.sum_prod_type]
  simp only [aggregate,board_cell,countAt,loc,sum_mul,Nat.cast_sum]

lemma row_upper (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hh : H ≤ z) (hk : 1 ≤ K)
    (hτ : ∀ a ∈ frequencies F (b-r), (monicDivisors (normalize a.val)).card ≤ K)
    (p : Frame L k) {u v : Tag F b r} (hu : u ∈ testSet F b r) (hv : v ∈ testSet F b r) :
    contribution z H (z+r+k-H) T D p u v ≤
      10*(K:ℝ)^2*(Fintype.card F:ℝ)^(4*z) +
      8 * (Fintype.card F:ℝ)^(4*H) *
        (((raw z (z+r+k-H) T D u.1.val v.1.val p (u.2,v.2) id)^2 +
         (raw z (z+r+k-H) T D u.1.val v.1.val p (u.2,v.2) Not)^2:ℕ):ℝ) := by
  apply (loose_bound ht hd hr hh hk hτ p hu hv).trans
  rw [aggregate_eq,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,mul_pow (K:ℝ),← pow_mul,
    mul_pow,← pow_mul,show 2*z*2 = 4*z by omega,show (H+H)*2 = 4*H by omega,← mul_assoc]
  refine add_le_add le_rfl ?_
  have h (x y t : ℝ) (ht : 0 ≤ t) :
      4*((x+y)^2*t) ≤ 8*t*(x^2+y^2) := by
    nlinarith [mul_nonneg (sq_nonneg (x-y)) ht]
  exact h _ _ _ (by positivity)


lemma zero_size (L : F[X]) (k : ℕ) : (frameZero L k).card ≤ Fintype.card F^k := by
  rw [← card_V,← card_univ]
  refine card_le_card_of_injOn (fun p => (⟨PP k 1 p.1.1,PP_mem' _ _ _⟩ : V F k))
    (fun _ _ => mem_univ _) ?_
  intro p hp q hq he
  have h : baseC p = baseC q :=
    Subtype.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact base_equal h (PP_inj (congrArg Subtype.val he))

lemma test_size (F : Type) [Field F] [Fintype F] (b r : ℕ) (hr : r ≤ b) :
    (testSet F b r).card ≤ Fintype.card F^b := by
  have he := card_le_univ (testSet F b r)
  rw [Fintype.card_prod,card_V,card_V,← pow_add,Nat.sub_add_cancel hr] at he
  exact he

def rawSum (z d b r k : ℕ) (T : Finset F[X]) (D L : F[X]) (e : Prop → Prop) :=
  ∑ p ∈ frameZero L k, ∑ i ∈ testSet F b r, ∑ j ∈ testSet F b r,
    raw z d T D i.1.val j.1.val p (i.2,j.2) e ^ 2

lemma rawSum_eq (z d b r k : ℕ) (T : Finset F[X]) (D L : F[X]) (e : Prop → Prop) :
    rawSum z d b r k T D L e =
      ∑ a ∈ frequencies F (b-r), ∑ b' ∈ frequencies F (b-r),
        diagonal z d k r L T D a.val b'.val e := by
  simp only [rawSum,testSet,sum_product,diagonal,Fintype.sum_prod_type]
  simp_rw [sum_comm (s := (univ : Finset (V F r))) (t := frequencies F (b-r))]
  simp_rw [sum_comm (s := frameZero L k) (t := frequencies F (b-r))]

lemma subtotal_zero (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hh : H ≤ z) (hk : 1 ≤ K) (hb : r ≤ b)
    (hτ : ∀ a ∈ frequencies F (b-r), (monicDivisors (normalize a.val)).card ≤ K)
    (L : F[X]) (k : ℕ) :
    (∑ p ∈ frameZero L k, subtotal z H b r (z+r+k-H) T D p.2.val p.1.1 p.1.2) ≤
      (Fintype.card F:ℝ)^k * ((Fintype.card F:ℝ)^b * ((Fintype.card F:ℝ)^b *
        (10*(K:ℝ)^2*(Fintype.card F:ℝ)^(4*z)))) +
      8*(Fintype.card F:ℝ)^(4*H) *
        ((rawSum z (z+r+k-H) b r k T D L id + rawSum z (z+r+k-H) b r k T D L Not : ℕ):ℝ) := by
  unfold subtotal
  apply (sum_le_sum (s := frameZero L k) fun p _ => sum_le_sum (s := testSet F b r)
    fun _ hu => sum_le_sum (s := testSet F b r)
    fun _ hv => row_upper ht hd hr hh hk hτ p hu hv).trans
  simp only [rawSum,Nat.cast_add,Nat.cast_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    mul_add]
  have he : ((testSet F b r).card:ℝ) ≤ (Fintype.card F:ℝ)^b := by
    exact_mod_cast test_size F b r hb
  have hf : ((frameZero L k).card:ℝ) ≤ (Fintype.card F:ℝ)^k := by
    exact_mod_cast zero_size L k
  gcongr

end DswBreach.Cells
end
end

/- ZeroTotal -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

lemma limit_zero {q K : ℝ} (hq : 1 ≤ q) (hk : 1 ≤ K) (u v : ℝ)
    (hh : H ≤ z) (hb : r ≤ b) (he : f+2*r+1 = z+H+b)
    (hf : f = 2*z+k) (hd : d = z+r+k-H)
    (hu : u ≤ ((b-r:ℕ):ℝ)*K^4*q^((d-(r+k))+2*z+(d+(b-r)+1)))
    (hv : v ≤ K^4*q^(2*(d-(r+k))+(d+(d-k)+2*(b-r)))) :
    q^k * (q^b * (q^b * (10*K^2*q^(4*z)))) + 8*q^(4*H)*(u+v) ≤
      (18+8*((b-r:ℕ):ℝ))*K^4*q^(2*z+f+2*H+b+1+(b-2*H)) := by
  let n := 2*z+f+2*H+b+1+(b-2*H)
  have hp : 0 < q := by linarith
  have h₁ : q^k * (q^b * (q^b * (10*K^2*q^(4*z)))) ≤ 10*K^4*q^n := by
    calc
      _ = 10*K^2*q^(k+b+b+4*z) := by simp only [pow_add];ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide : 2 ≤ 4)) (by norm_num))
        (pow_le_pow_right₀ hq (by unfold n;omega)) (by positivity) (by positivity)
  have h₂ : q^(4*H)*u ≤ ((b-r:ℕ):ℝ)*K^4*q^n := by
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ q^(4*H))).trans
    rw [mul_left_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by unfold n;omega)) (by positivity)
  have h₃ : q^(4*H)*v ≤ K^4*q^n := by
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ q^(4*H))).trans
    rw [mul_left_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by unfold n;omega)) (by positivity)
  change _ ≤ _ * q^n
  linarith

theorem zero_total (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hh : H ≤ z) (hk : 1 ≤ K) (hb : r ≤ b)
    (he : f+2*r+1 = z+H+b) (hf : f = 2*z+k)
    (hτ : lossAt F (2*(k+(z+r+k-H+k))) K) (L : F[X]) :
    (∑ p ∈ frameZero L k, subtotal z H b r (z+r+k-H) T D p.2.val p.1.1 p.1.2) ≤
      (18+8*((b-r:ℕ):ℝ))*(K:ℝ)^4*(Fintype.card F:ℝ)^(2*z+f+2*H+b+1+(b-2*H)) := by
  have ht' (a : V F (b-r)) (ha : a ∈ frequencies F (b-r)) :
      (monicDivisors (normalize a.val)).card ≤ K :=
    hτ _ (monic_normalize (mem_filter.mp ha).2).ne_zero
      (by rw [natDegree_normalize]; have := freq_degree ha; omega)
  apply (subtotal_zero ht hd hr hh hk hb ht' L k).trans
  rw [Nat.cast_add,rawSum_eq,rawSum_eq]
  refine limit_zero (Nat.one_le_cast.mpr Fintype.card_pos) (Nat.one_le_cast.mpr hk)
    _ _ hh hb he hf rfl ?_ ?_
  · exact_mod_cast exact_sq (m := b-r) ht hd hr (by omega) (by omega) L hτ
  exact_mod_cast other_sq (m := b-r) ht hd hr (by omega) (by omega) L hτ

end DswBreach.Cells
end
end

/- Special -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def factors (f : F[X]) :=
  ((monicDivisors f) ×ˢ (univ : Finset F)).image fun p => C p.2 * p.1

lemma mem_factors {f X₁ : F[X]} (hf : f ≠ 0) (h : X₁ ∣ f) : X₁ ∈ factors f := by
  have hx : X₁ ≠ 0 := ne_zero_of_dvd_ne_zero hf h
  refine mem_image.mpr ⟨(normalize X₁,X₁.leadingCoeff),mem_product.mpr ⟨?_,mem_univ _⟩,
    leadingCoeff_mul_normalize _⟩
  exact (mem_monicDivisors_iff hf).mpr
    ⟨monic_normalize hx,(normalize_associated _).dvd_iff_dvd_left.mpr h⟩

lemma factors_bound {f : F[X]} (h : (monicDivisors f).card ≤ K) :
    (factors f).card ≤ K*Fintype.card F := by
  apply card_image_le.trans
  rw [card_product,card_univ]
  exact Nat.mul_le_mul_right _ h

def Special (z : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Location L k r d) :=
  (baseC p.1).val ≠ 0 ∧ detAt a B p = 0 ∧ (countAt z T D a B p).Nonempty

def firstFactor (a : F[X]) (p : Location L k r d) :=
  p.1.2.val 0 0 * (a*X^k) + (baseC p.1).val * offset a p.1.1.1 p.2.2.1

def secondFactor (B : F[X]) (p : Location L k r d) :=
  p.1.2.val 1 1 * (B*X^k) + (baseC p.1).val * (-offset B p.1.1.2 p.2.2.2)

def target (a B : F[X]) (k : ℕ) := a*X^k*(B*X^k)

variable {p q : Location L k r d}

omit [Fintype F] in
lemma target_ne (ha : a ≠ 0) (hb : B ≠ 0) (k : ℕ) : target a B k ≠ 0 :=
  mul_ne_zero (mul_ne_zero ha (monic_X_pow k).ne_zero)
    (mul_ne_zero hb (monic_X_pow k).ne_zero)

lemma Special.product (h : Special z T D a B p) :
    firstFactor a p * secondFactor B p = target a B k := by
  apply sub_eq_zero.mp
  have e := (asForm p.1.2.val p.1.2.2.1).product (a*X^k) (B*X^k)
    (offset a p.1.1.1 p.2.2.1) (-offset B p.1.1.2 p.2.2.2)
  change firstFactor a p * secondFactor B p - target a B k = (baseC p.1).val * detAt a B p at e
  rwa [h.2.1,mul_zero] at e

lemma Special.first (h : Special z T D a B p) (ha : a ≠ 0) (hb : B ≠ 0) :
    firstFactor a p ∈ factors (target a B k) :=
  mem_factors (target_ne ha hb k) ⟨_,h.product.symm⟩

lemma Special.second (h : Special z T D a B p) (h' : Special z T D a B q)
    (ha : a ≠ 0) (hb : B ≠ 0) (e : firstFactor a p = firstFactor a q) :
    secondFactor B p = secondFactor B q := by
  have hn := target_ne ha hb k
  rw [← h.product] at hn
  apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
  rw [h.product,e,h'.product]

lemma Special.low (h : Special z T D a B p) (ht : ∀ P ∈ T, IsCoprime P D) :
    X^k ∣ offset a p.1.1.1 p.2.2.1 ∧ X^k ∣ offset B p.1.1.2 p.2.2.2 :=
  support_low (G := 1) ht ⟨h.2.2,one_dvd _⟩

lemma Special.first_cong (h : Special z T D a B p)
    (ht : ∀ P ∈ T, IsCoprime P D) :
    (baseC p.1).val*X^k ∣ firstFactor a p-p.1.2.val 0 0*(a*X^k) := by
  rw [firstFactor,add_sub_cancel_left]
  exact mul_dvd_mul dvd_rfl (h.low ht).1

lemma Special.second_cong (h : Special z T D a B p)
    (ht : ∀ P ∈ T, IsCoprime P D) :
    (baseC p.1).val*X^k ∣ secondFactor B p-p.1.2.val 1 1*(B*X^k) := by
  rw [secondFactor,add_sub_cancel_left]
  exact mul_dvd_mul dvd_rfl (dvd_neg.mpr (h.low ht).2)

omit [Fintype F] in
lemma inverse_difference {A A' E E' c : F[X]} (hx : c ∣ A*E-1)
    (hy : c ∣ A'*E'-1) (hb : c ∣ B*(E-E')) : c ∣ B*(A-A') := by
  convert dvd_sub (dvd_mul_of_dvd_right hx (B*A')) (dvd_add
    (dvd_mul_of_dvd_right hy (B*A)) (dvd_mul_of_dvd_right hb (A*A'))) using 1
  ring


omit [Fintype F] in
lemma shifted {c A A' U W : F[X]} (h : c*X^k ∣ U-A*(a*X^k))
    (h' : c*X^k ∣ W-A'*(a*X^k)) (he : U = W) :
    c ∣ a*(A-A') := by
  subst W
  have e := dvd_sub h' h
  rw [sub_sub_sub_cancel_left,← sub_mul,← mul_assoc,mul_dvd_mul_iff_right
    (monic_X_pow k).ne_zero,mul_comm] at e
  exact e

lemma Special.left_rel (hp : Special z T D a B p) :
    Link (baseC p.1).val p.1.1.2 p.1.1.1 (p.1.2.val 1 1) (p.1.2.val 0 0) :=
  ((fits_link hp.1 (sg_prop p.1.2).1).mp (sg_prop p.1.2).2.2).2

lemma base_common (hp : Special z T D a B p) (hq : Special z T D a B q)
    (ht : ∀ P ∈ T, IsCoprime P D) (ha : a ≠ 0) (hb : B ≠ 0)
    (hc : baseC p.1 = baseC q.1) (he : firstFactor a p = firstFactor a q) :
    let c := normalize (baseC p.1).val
    c / common c a B ∣ (p.1.2.val 0 0 - 1) - (q.1.2.val 0 0 - 1) := by
  have h₁ := hq.first_cong ht
  have h₂ := hq.second_cong ht
  have h₃ := hq.left_rel.1
  rw [← hc] at h₁ h₂ h₃
  have hx := shifted (hp.first_cong ht) h₁ he
  have hy := shifted (hp.second_cong ht) h₂ (hp.second hq ha hb he)
  have hb' := inverse_difference hp.left_rel.1 h₃ hy
  have hh := normalize_associated (baseC p.1).val
  dsimp only
  rw [sub_sub_sub_cancel_right]
  exact common_class (monic_normalize hp.1) (hh.dvd_iff_dvd_left.mpr hx) (hh.dvd_iff_dvd_left.mpr hb')

lemma pair_shift (hp : Special z T D a B p)
    (hc : baseC p.1 = baseC q.1) (he : firstFactor a p = firstFactor a q)
    (hA : p.1.2.val 0 0 = q.1.2.val 0 0) :
    a * (PP k 1 p.1.1.1 - PP k 1 q.1.1.1) ∈ V F d := by
  unfold firstFactor at he
  rw [← hc,← hA] at he
  have h := mul_left_cancel₀ hp.1 (add_left_cancel he)
  unfold offset word at h
  rw [show a * (PP k 1 p.1.1.1 - PP k 1 q.1.1.1) =
    p.2.2.1.val-q.2.2.1.val by linear_combination -h]
  exact (V F _).sub_mem p.2.2.1.property q.2.2.1.property

lemma Special.determine (hp : Special z T D a B p) (hq : Special z T D a B q)
    (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0)
    (hc : baseC p.1 = baseC q.1) (he : firstFactor a p = firstFactor a q)
    (hs : p.1.1.1 = q.1.1.1) : p = q := by
  have hf := base_equal hc hs
  have h' := hp.second hq ha hb he
  unfold firstFactor at he
  unfold secondFactor at h'
  rw [← hf] at he h'
  have hx := mul_left_cancel₀ hp.1 (add_left_cancel he)
  have hy := neg_inj.mp (mul_left_cancel₀ hp.1 (add_left_cancel h'))
  unfold offset word at hx hy
  refine labels_determine (G := 1) ht hd hr ⟨hp.2.2,one_dvd _⟩ ⟨hq.2.2,one_dvd _⟩ hf ?_ ?_
  · exact Subtype.ext (add_left_cancel (sub_left_injective hx))
  exact Subtype.ext (add_left_cancel (sub_left_injective hy))

end DswBreach.Cells
end
end

/- SpecialCount -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}
variable {S : Finset (Location L k r d)}

lemma a_fixed (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Special z T D a B p)
    (hc : ∀ p ∈ S, ∀ q ∈ S, baseC p.1 = baseC q.1)
    (he : ∀ p ∈ S, ∀ q ∈ S, firstFactor a p = firstFactor a q)
    (hA : ∀ p ∈ S, ∀ q ∈ S, p.1.2.val 0 0 = q.1.2.val 0 0) :
    S.card ≤ Fintype.card F ^ (d-a.natDegree) := by
  rcases S.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  rw [← card_box F (d-a.natDegree)]
  refine card_le_card_of_injOn (fun p => PP k 1 p.1.1.1 - PP k 1 q.1.1.1) ?_ ?_
  · intro p hp
    exact mem_box.mpr ((mul_short_iff ha _ _).mp (pair_shift (hs p hp)
      (hc p hp q hq) (he p hp q hq) (hA p hp q hq)))
  intro p hp u hu hh
  exact (hs p hp).determine (hs u hu) ht hd hr ha hb (hc p hp u hu)
    (he p hp u hu) (PP_inj (sub_left_injective hh))

def commonAB (a B : F[X]) := common (normalize a) a B

lemma bound_classes (ht : ∀ P ∈ T, IsCoprime P D) (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Special z T D a B p)
    (hc : ∀ p ∈ S, ∀ q ∈ S, baseC p.1 = baseC q.1)
    (he : ∀ p ∈ S, ∀ q ∈ S, firstFactor a p = firstFactor a q) :
    (S.image fun p => p.1.2.val 0 0-1).card ≤ Fintype.card F^(commonAB a B).natDegree := by
  rcases S.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  let N := normalize (baseC q.1).val
  let G := common N a B
  have hn : N.Monic := monic_normalize (hs q hq).1
  have hg : G ∈ divisors3 N a B := common_mem hn a B
  have hdiv : G ∣ commonAB a B := by
    have hh := (mem_filter.mp hg).2
    exact dvd_common.mpr ⟨(normalize_associated _).dvd_iff_dvd_right.mpr hh.1,hh⟩
  have hne := ((mem_divisors3 (monic_normalize ha).ne_zero).mp
    (common_mem (monic_normalize ha) a B)).1.ne_zero
  apply le_trans _ (Nat.pow_le_pow_right Fintype.card_pos (natDegree_le_of_dvd hdiv hne))
  obtain ⟨hm,hh,_⟩ := div_monic_of_mem_monicDivisors hn (mem_filter.mp hg).1
  have hv := ((mem_divisors3 hn.ne_zero).mp hg).1
  have e := card_class hv hm (q.1.2.val 0 0-1)
  rw [hh] at e
  rw [← e]
  let f : F[X] → V F N.natDegree := fun x =>
    if h : x ∈ V F N.natDegree then ⟨x,h⟩ else 0
  have hf (p) (hp : p ∈ S) : (f (p.1.2.val 0 0-1)).val = p.1.2.val 0 0-1 := by
    have h := (link_degs (hs p hp).1 (hs p hp).left_rel).2
    have h' : p.1.2.val 0 0-1 ∈ V F N.natDegree := by
      unfold N
      rw [natDegree_normalize,← hc p hp q hq]
      exact h
    simp [f,h']
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hf p hp]
    exact dvd_sub_comm.mp (base_common (hs q hq) (hs p hp) ht ha hb
      (hc q hq p hp) (he q hq p hp))
  intro x hx y hy h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  exact (hf p hp).symm.trans ((congrArg Subtype.val h).trans (hf u hu))


lemma special_fixed (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Special z T D a B p)
    (hc : ∀ p ∈ S, ∀ q ∈ S, baseC p.1 = baseC q.1)
    (he : ∀ p ∈ S, ∀ q ∈ S, firstFactor a p = firstFactor a q) :
    S.card ≤ Fintype.card F^(commonAB a B).natDegree * Fintype.card F^(d-a.natDegree) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (bound_classes ht ha hb hs hc he))
  refine fibre_count _ _ (fun p => p.1.2.val 0 0-1) _ (fun p hp => mem_image_of_mem _ hp) ?_
  intro x _
  refine a_fixed ht hd hr ha hb (fun p hp => hs p (mem_filter.mp hp).1) ?_ ?_ ?_
  · exact fun p hp q hq => hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  · exact fun p hp q hq => he p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  exact fun p hp q hq => sub_left_injective ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

def charge (q d : ℕ) (a B : F[X]) :=
  q^(commonAB a B).natDegree * q^(d-a.natDegree)

lemma special_bound (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Special z T D a B p)
    (hτ : (monicDivisors (target a B k)).card ≤ K) :
    S.card ≤ (K*Fintype.card F) * (Fintype.card F^k * charge (Fintype.card F) d a B) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (factors_bound hτ))
  refine fibre_count _ _ (firstFactor a) _ (fun p hp => (hs p hp).first ha hb) ?_
  intro X₁ _
  rw [← card_V,← card_univ]
  refine fibre_count _ _ (fun p => baseC p.1) _ (fun _ _ => mem_univ _) ?_
  intro c _
  refine special_fixed ht hd hr ha hb (fun p hp => hs p (mem_filter.mp (mem_filter.mp hp).1).1)
    ?_ ?_
  · exact fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  exact fun _ hp _ hq => (mem_filter.mp (mem_filter.mp hp).1).2.trans
    (mem_filter.mp (mem_filter.mp hq).1).2.symm

lemma sum_common (ha : a ≠ 0) (h : a.natDegree ≤ m) :
    (∑ b ∈ frequencies F m, Fintype.card F^(commonAB a b.val).natDegree) ≤
      (monicDivisors (normalize a)).card * Fintype.card F^m := by
  have he (b : V F m) : Fintype.card F^(commonAB a b.val).natDegree ≤
      ∑ G ∈ monicDivisors (normalize a),
        if G ∣ b.val then 1*Fintype.card F^(0+G.natDegree) else 0 := by
    have hg := mem_filter.mp (common_mem (monic_normalize ha) a b.val)
    apply le_trans _ (single_le_sum (f := fun G : F[X] =>
      if G ∣ b.val then 1*Fintype.card F^(0+G.natDegree) else 0) (fun _ _ => Nat.zero_le _) hg.1)
    rw [ite_eq_left hg.2.2,zero_add,one_mul]
    exact le_rfl
  apply (sum_le_sum (fun b _ => he b)).trans
  rw [sum_comm]
  refine sum_le_card_nsmul _ _ _ fun G hG => ?_
  obtain ⟨hg,hd⟩ := (mem_monicDivisors_iff (monic_normalize ha).ne_zero).mp hG
  have he' := natDegree_le_of_dvd hd (monic_normalize ha).ne_zero
  rw [natDegree_normalize] at he'
  simpa only [one_mul,zero_add] using pay_factor hg (he'.trans h) 1 0


lemma sum_charge (hm : d ≤ m)
    (hτ : ∀ a ∈ frequencies F m, (monicDivisors (normalize a.val)).card ≤ K)
    (hx : (monicDivisors ((X:F[X])^k)).card ≤ K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m, charge (Fintype.card F) d a.val b.val) ≤
      m*K^2*Fintype.card F^(2*m+1) := by
  let q := Fintype.card F
  have hp : 0 < q := Fintype.card_pos
  have he (a : V F m) (ha : a ∈ frequencies F m) :
      (∑ b ∈ frequencies F m, charge q d a.val b.val) ≤
      (K*q^m) * (q^(0+(m-a.val.natDegree)) * q^ell a.val k) := by
    simp only [charge,← sum_mul]
    apply Nat.mul_le_mul
    · exact (sum_common (mem_filter.mp ha).2 (freq_degree ha).le).trans (Nat.mul_le_mul_right _ (hτ a ha))
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by omega)
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  apply (Nat.mul_le_mul_left _ ((weighted_ell F k 0 m).trans
    (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hx)))).trans_eq
  unfold q
  rw [zero_add,show 2*m+1 = m+(m+1) by omega,pow_add _ m (m+1)]
  ring

def exactOff (z : ℕ) (T : Finset F[X]) (D a B : F[X]) (L : F[X]) (k r d : ℕ) :=
  (locations L k r d).filter (Special z T D a B)

omit [Fintype F] in
lemma target_limit (ha : a.natDegree ≤ d) (hb : B.natDegree ≤ d) (k : ℕ) :
    (target a B k).natDegree ≤ 2*(d+k) := by
  rw [target,two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add ha (natDegree_X_pow k).le))
    (natDegree_mul_le.trans (Nat.add_le_add hb (natDegree_X_pow k).le)))

theorem one_special (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hm : m = d+1) (L : F[X]) (hτ : lossAt F (2*(d+k)) K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m,
      (exactOff z T D a.val b.val L k r d).card) ≤
      m*K^3 * Fintype.card F^(2*m+k+2) := by
  have hh (a : V F m) (ha : a ∈ frequencies F m) : a.val.natDegree ≤ d :=
    by have := freq_degree ha;omega
  have hb (a : V F m) (ha : a ∈ frequencies F m) (b : V F m) (hb : b ∈ frequencies F m) :=
    special_bound ht hd hr (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (S := exactOff z T D a.val b.val L k r d)
      (fun p hp => (mem_filter.mp hp).2)
      (hτ _ (target_ne (mem_filter.mp ha).2 (mem_filter.mp hb).2 k)
        (target_limit (hh a ha) (hh b hb) k))
  have hn (a : V F m) (ha : a ∈ frequencies F m) :
      (monicDivisors (normalize a.val)).card ≤ K :=
    hτ _ (monic_normalize (mem_filter.mp ha).2).ne_zero (by
      rw [natDegree_normalize];have := hh a ha;omega)
  have he := sum_charge (d := d) (by omega : d ≤ m) hn
    (hτ _ (monic_X_pow k).ne_zero (by rw [natDegree_X_pow];omega))
  apply (sum_le_sum (fun a ha => sum_le_sum (hb a ha))).trans
  simp only [← mul_sum]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans_eq
  rw [show 2*m+k+2 = k+(2*m+1)+1 by omega,pow_succ (Fintype.card F) (k+(2*m+1)),pow_add _ k]
  ring

end DswBreach.Cells
end
end

/- SpecialPair -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

abbrev Twin (L : F[X]) (k r d : ℕ) := Location L k r d × Location L k r d

structure Apart (z : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Twin L k r d) : Prop where
  fst : Special z T D a B p.1
  snd : Special z T D a B p.2
  base : p.1.1 = p.2.1
  ne : p.1.2.2.1 ≠ p.2.2.2.1

variable {p : Twin L k r d} {S : Finset (Twin L k r d)}

lemma Apart.difference (h : Apart z T D a B p) :
    firstFactor a p.1 - firstFactor a p.2 =
      (baseC p.1.1).val * (p.1.2.2.1.val-p.2.2.2.1.val) := by
  unfold firstFactor offset word
  rw [← h.base]
  ring

lemma Apart.difference_ne (h : Apart z T D a B p) :
    firstFactor a p.1 - firstFactor a p.2 ≠ 0 := by
  rw [h.difference]
  exact mul_ne_zero h.fst.1 (sub_ne_zero.mpr (fun e => h.ne (Subtype.ext e)))

lemma Apart.difference_small (h : Apart z T D a B p) :
    (firstFactor a p.1 - firstFactor a p.2).natDegree ≤ 2*(d+k) := by
  have hn := degree_box (baseC p.1.1).property
  have hm := degree_box ((V F d).sub_mem p.1.2.2.1.property p.2.2.2.1.property)
  rw [h.difference]
  exact natDegree_mul_le.trans ((Nat.add_le_add hn hm).trans (by omega))

def imageKey (a : F[X]) (p : Twin L k r d) := (firstFactor a p.1,firstFactor a p.2)
def bottom (p : Twin L k r d) := (baseC p.1.1).val

lemma same_keys (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Apart z T D a B p)
    (he : ∀ p ∈ S, ∀ q ∈ S, imageKey a p = imageKey a q)
    (hc : ∀ p ∈ S, ∀ q ∈ S, bottom p = bottom q) :
    S.card ≤ charge (Fintype.card F) d a B := by
  have hi : Set.InjOn Prod.fst (S : Set (Twin L k r d)) := by
    intro p hp q hq h
    have h' : p.2.1 = q.2.1 :=
      (hs p hp).base.symm.trans ((congrArg Prod.fst h).trans (hs q hq).base)
    have he' : firstFactor a p.2 = firstFactor a q.2 := congrArg Prod.snd (he p hp q hq)
    exact Prod.ext h ((hs p hp).snd.determine (hs q hq).snd ht hd hr ha hb
      (congrArg baseC h') he' (congrArg (fun f => f.1.1) h'))
  rw [← card_image_of_injOn hi]
  refine special_fixed (z := z) ht hd hr ha hb ?_ ?_ ?_
  · rintro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (hs p hp).fst
  · intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact Subtype.ext (hc p hp q hq)
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  exact congrArg Prod.fst (he p hp q hq)


lemma given_keys (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0)
    (hs : ∀ p ∈ S, Apart z T D a B p)
    (he : ∀ p ∈ S, ∀ q ∈ S, imageKey a p = imageKey a q)
    (hτ : lossAt F (2*(d+k)) K) :
    S.card ≤ K*Fintype.card F * charge (Fintype.card F) d a B := by
  rcases S.eq_empty_or_nonempty with h | ⟨q,hq⟩
  · simp [h]
  have hb' := factors_bound (hτ _ (hs q hq).difference_ne (hs q hq).difference_small)
  apply le_trans _ (Nat.mul_le_mul_right _ hb')
  refine fibre_count _ _ bottom _ ?_ ?_
  · intro p hp
    have he' : firstFactor a p.1 = firstFactor a q.1 := congrArg Prod.fst (he p hp q hq)
    have he'' : firstFactor a p.2 = firstFactor a q.2 := congrArg Prod.snd (he p hp q hq)
    apply mem_factors (hs q hq).difference_ne
    rw [← he',← he'',(hs p hp).difference]
    exact dvd_mul_right _ _
  intro c _
  refine same_keys ht hd hr ha hb (fun p hp => hs p (mem_filter.mp hp).1) ?_ ?_
  · exact fun p hp q hq => he p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  exact fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm

lemma apart_bound (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (ha : a ≠ 0) (hb : B ≠ 0) (had : a.natDegree ≤ d) (hbd : B.natDegree ≤ d)
    (hs : ∀ p ∈ S, Apart z T D a B p)
    (hτ : lossAt F (2*(d+k)) K) :
    S.card ≤ (K*Fintype.card F)^3 * charge (Fintype.card F) d a B := by
  let U := factors (target a B k)
  have he : U.card ≤ K*Fintype.card F :=
    factors_bound (hτ _ (target_ne ha hb k) (target_limit had hbd k))
  rw [pow_succ,sq,mul_assoc]
  have hu : (U ×ˢ U).card ≤ K*Fintype.card F * (K*Fintype.card F) := by
    rw [card_product]
    exact Nat.mul_le_mul he he
  apply le_trans _ (Nat.mul_le_mul_right _ hu)
  refine fibre_count _ _ (imageKey a) _ ?_ ?_
  · exact fun p hp => mem_product.mpr ⟨(hs p hp).fst.first ha hb,(hs p hp).snd.first ha hb⟩
  intro y _
  refine given_keys ht hd hr ha hb (fun p hp => hs p (mem_filter.mp hp).1) ?_ hτ
  exact fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm

def separated (z : ℕ) (T : Finset F[X]) (D a B L : F[X]) (k r d : ℕ) :=
  ((locations L k r d) ×ˢ (locations L k r d)).filter (Apart z T D a B)

theorem two_special (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hm : m = d+1) (L : F[X]) (hτ : lossAt F (2*(d+k)) K) :
    (∑ a ∈ frequencies F m, ∑ b ∈ frequencies F m,
      (separated z T D a.val b.val L k r d).card) ≤
      m*K^5 * Fintype.card F^(2*m+4) := by
  have hh (a : V F m) (ha : a ∈ frequencies F m) : a.val.natDegree ≤ d :=
    by have := freq_degree ha;omega
  have hb (a : V F m) (ha : a ∈ frequencies F m) (b : V F m) (hb : b ∈ frequencies F m) :=
    apart_bound ht hd hr (mem_filter.mp ha).2 (mem_filter.mp hb).2 (hh a ha) (hh b hb)
      (S := separated z T D a.val b.val L k r d) (fun p hp => (mem_filter.mp hp).2) hτ
  have hn (a : V F m) (ha : a ∈ frequencies F m) :
      (monicDivisors (normalize a.val)).card ≤ K :=
    hτ _ (monic_normalize (mem_filter.mp ha).2).ne_zero (by
      rw [natDegree_normalize];have := hh a ha;omega)
  have he := sum_charge (d := d) (by omega : d ≤ m) hn
    (hτ _ (monic_X_pow k).ne_zero (by rw [natDegree_X_pow];omega))
  apply (sum_le_sum (fun a ha => sum_le_sum (hb a ha))).trans
  simp only [← mul_sum]
  apply (Nat.mul_le_mul_left _ he).trans_eq
  rw [show 2*m+4 = 2*m+1+3 by omega,pow_add _ (2*m+1) 3]
  ring

end DswBreach.Cells
end
end

/- CountingTable -/
section
noncomputable section
open Finset
open scoped Classical
namespace DswBreach.Table
variable {I J : Type} [Fintype I] [Fintype J]

def distinctPairs (S : Finset (I × J)) := (S ×ˢ S).filter fun p => p.1.1 ≠ p.2.1

def sumAll (f : I → J → ℝ) := ∑ i, ∑ j, f i j

lemma between (S : Finset (I × J)) (f : I → J → ℝ) {D : ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (hb : ∀ i j, f i j ≤ D)
    (hs : ∀ i j, (i,j) ∉ S → f i j = 0) (hd : 0 ≤ D) :
    (∑ i, ∑ j, f i j * ∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j, f u v) ≤
      ((distinctPairs S).card:ℝ)*D^2 := by
  let U : Finset (I × J) := univ
  have hS : distinctPairs S = (U ×ˢ U).filter (fun x => x ∈ distinctPairs S) := by ext x;simp [U]
  rw [← nsmul_eq_mul,← sum_const,hS, sum_filter]
  rw [sum_product]
  simp only [U,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_sum]
  apply le_trans (b := ∑ u ∈ univ.erase i, ∑ v ∈ univ.erase j,
    if ((i,j),(u,v)) ∈ distinctPairs S then D^2 else 0)
  · refine sum_le_sum fun u hu => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    by_cases h₁ : (i,j) ∈ S
    · by_cases h₂ : (u,v) ∈ S
      · have h : ((i,j),(u,v)) ∈ distinctPairs S :=
          mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,(mem_erase.mp hu).1.symm⟩
        rw [ite_eq_left h,sq]
        exact mul_le_mul (hb _ _) (hb _ _) (hf _ _) hd
      rw [hs u v h₂,mul_zero]
      split <;> positivity
    rw [hs i j h₁,zero_mul]
    split <;> positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) ?_) ?_
  · intro _ _ _
    exact sum_nonneg fun _ _ => by split <;> positivity
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (erase_subset j univ)
    (fun _ _ _ => by split <;> positivity)

lemma count_mixed (S : Finset (I × J)) (f : I → J → ℝ) (X : I → ℝ) (Y : J → ℝ) (r : ℝ)
    {C D : ℝ} (hc : 0 ≤ C) (hf : ∀ i j, 0 ≤ f i j) (hb : ∀ i j, f i j ≤ D)
    (hs : ∀ i j, (i,j) ∉ S → f i j = 0)
    (hx : ∀ i, X i ≤ C) (hy : ∀ j, Y j ≤ C) :
    (∑ i, ∑ j, f i j * (r+X i+Y j)) ≤
      sumAll f * r + (S.card:ℝ)*(D*(C+C)) := by
  have hs' : (∑ i, ∑ j, f i j * (X i+Y j)) ≤ (S.card:ℝ)*(D*(C+C)) := by
    rw [← nsmul_eq_mul,← sum_const]
    have he : (∑ i, ∑ j, f i j * (X i+Y j)) = ∑ x : I × J, f x.1 x.2 * (X x.1+Y x.2) :=
      by rw [Fintype.sum_prod_type]
    rw [he,← sum_subset (subset_univ S) (by
      intro x _ h
      rw [hs _ _ h,zero_mul])]
    exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (add_le_add (hx x.1) (hy x.2))
      (hf x.1 x.2)).trans (mul_le_mul_of_nonneg_right (hb _ _) (add_nonneg hc hc))
  simp_rw [add_assoc r,mul_add _ r,sum_add_distrib]
  unfold sumAll
  simp only [sum_mul]
  exact add_le_add le_rfl hs'


lemma count_square (A : Option I → Option J → ℝ)
    (S : Finset (I × J)) (f : I → J → ℝ) (X : I → ℝ) (Y : J → ℝ) {C D : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : ∀ i j, 0 ≤ f i j) (hb : ∀ i j, f i j ≤ D)
    (hs : ∀ i j, (i,j) ∉ S → f i j = 0)
    (hx : ∀ i, X i ≤ C) (hy : ∀ j, Y j ≤ C)
    (h₁ : ∀ i, (∑ j : J, A (some i) (some j)) ≤ A (some i) none + X i)
    (h₂ : ∀ j, (∑ i : I, A (some i) (some j)) ≤ A none (some j) + Y j)
    (ha : ∀ i j, f i j ≤ A (some i) (some j)) :
    pair A A ≤ A none none^2 - sumAll f^2 +
      (∑ i : I, ∑ j : J, (A (some i) (some j) - f i j)^2) +
      4*C*D*(S.card:ℝ) + ((distinctPairs S).card:ℝ)*D^2 := by
  apply (apply_bound A f X Y hf h₁ h₂ ha).trans
  have he := count_mixed S f X Y (A none none - sumAll f) hc hf hb hs hx hy
  have h := between S f hf hb hs hd
  unfold sumAll at *
  linarith

end DswBreach.Table
end
end

/- OffRow -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def mass (z H : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Frame L k)
    (u : V F r × V F r) (i j : V F d) :=
  if detAt a B (loc p u (i,j)) = 0 then
    ((countAt z T D a B (loc p u (i,j))).card:ℝ) * (Fintype.card F:ℝ)^(H+H) else 0

def excess (z H d : ℕ) (T : Finset F[X]) (D : F[X]) (p : Frame L k) (i j : Tag F b r) :=
  (board z H d T D p.2.val p.1.1 p.1.2 i j none none)^2 -
    Table.sumAll (mass (d := d) z H T D i.1.val j.1.val p (i.2,j.2)) ^ 2

lemma marginal_upper (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (ha : a ≠ 0)
    {π : Event F z → V F z} (hi : Distinct (events z T g) π)
    (hτ : (monicDivisors (normalize a)).card ≤ K) (s : Fin k → F) (μ : F[X]) (i : V F d) :
    Table.marginal (events z T g) (side D a μ H π s) i ≤
      (K:ℝ) * (Fintype.card F:ℝ)^(z+H) := by
  rw [marginal_card,pow_add,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (line_mass (μ := μ) (s := s) ht ha hi i).trans (Nat.mul_le_mul_right _ hτ)

lemma mass_nonneg (z H : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Frame L k)
    (u : V F r × V F r) (i j : V F d) : 0 ≤ mass z H T D a B p u i j := by
  unfold mass
  split <;> positivity

lemma mass_bound (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D) (ha : a ≠ 0)
    (hτ : (monicDivisors (normalize a)).card ≤ K) (H : ℕ) (B : F[X]) (p : Frame L k)
    (u : V F r × V F r) (i j : V F d) :
    mass z H T D a B p u i j ≤ (K:ℝ) * (Fintype.card F:ℝ)^(z+(H+H)) := by
  unfold mass
  split
  · rw [pow_add _ z,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold countAt loc
    exact_mod_cast (cell_mass (μ := u.1.val) (ν := u.2.val) (B := B) (s := p.1.1) (t := p.1.2)
      ht p.2.2.1 ha i j).trans (Nat.mul_le_mul_right _ hτ)
  positivity

lemma mass_support (z H : ℕ) (T : Finset F[X]) (D a B : F[X]) (p : Frame L k)
    (u : V F r × V F r) (i j : V F d)
    (h : (i,j) ∉ selected z d T D a B p u id) : mass z H T D a B p u i j = 0 := by
  unfold mass
  split
  · rename_i he
    have hh : ¬ (countAt z T D a B (loc p u (i,j))).Nonempty :=
      fun hn => h (mem_filter.mpr ⟨mem_univ _,he,hn⟩)
    simp [not_nonempty_iff_eq_empty.mp hh]
  rfl

lemma mass_le (z H : ℕ) (T : Finset F[X]) (D : F[X]) (p : Frame L k)
    (u v : Tag F b r) (i j : V F d) :
    mass z H T D u.1.val v.1.val p (u.2,v.2) i j ≤
      board z H d T D p.2.val p.1.1 p.1.2 u v (some i) (some j) := by
  rw [board_cell,mass]
  split
  · exact le_rfl
  positivity

def residual (z H d : ℕ) (T : Finset F[X]) (D a B : F[X])
    (p : Frame L k) (u : V F r × V F r) :=
  ∑ v : PairLabels F d,
    if Regular a B (loc p u v) then
      (((countAt z T D a B (loc p u v)).card:ℝ) * (Fintype.card F:ℝ)^(H+H))^2 else 0

lemma residual_eq (z H d : ℕ) (T : Finset F[X]) (D : F[X]) (p : Frame L k)
    (u v : Tag F b r) :
    residual z H d T D u.1.val v.1.val p (u.2,v.2) =
      ∑ i, ∑ j, (board z H d T D p.2.val p.1.1 p.1.2 u v (some i) (some j) -
        mass z H T D u.1.val v.1.val p (u.2,v.2) i j)^2 := by
  rw [residual,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [board_cell,mass,Regular]
  split_ifs <;> simp [loc,countAt]
  tauto


theorem off_row (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hτ : ∀ a ∈ frequencies F (b-r), (monicDivisors (normalize a.val)).card ≤ K)
    (p : Frame L k) {u v : Tag F b r} (hu : u ∈ testSet F b r) (hv : v ∈ testSet F b r)
    (H d : ℕ) :
    contribution z H d T D p u v ≤ excess z H d T D p u v +
      residual z H d T D u.1.val v.1.val p (u.2,v.2) +
      4*((K:ℝ)*(Fintype.card F:ℝ)^(z+H))*((K:ℝ)*(Fintype.card F:ℝ)^(z+(H+H))) *
        (selected z d T D u.1.val v.1.val p (u.2,v.2) id).card +
      ((Table.distinctPairs (selected z d T D u.1.val v.1.val p (u.2,v.2) id)).card:ℝ) *
        ((K:ℝ)*(Fintype.card F:ℝ)^(z+(H+H)))^2 := by
  have hx := (mem_product.mp hu).1
  have hy := (mem_product.mp hv).1
  have hm := fun P h => (ht P h).1
  rw [contribution,excess,residual_eq]
  refine Table.count_square _ _ _
    (Table.marginal (events z T p.2.val) (obsL H D p.1.1 u))
    (Table.marginal (events z T p.2.val) (obsR H D p.1.2 v))
    (by positivity) (by positivity) (fun i j => mass_nonneg _ _ _ _ _ _ _ _ i j) ?_ (fun i j => mass_support _ _ _ _ _ _ _ _ i j) ?_ ?_ ?_ ?_
      (fun i j => mass_le z H T D p u v i j)
  · exact mass_bound ht (mem_filter.mp hx).2 (hτ _ hx) H _ p _
  · exact marginal_upper ht (mem_filter.mp hx).2 (distinct_left hm p.2.2.1) (hτ _ hx)
      p.1.1 u.2.val
  · exact marginal_upper ht (mem_filter.mp hy).2 (distinct_right hm p.2.2.1) (hτ _ hy)
      p.1.2 v.2.val
  · exact fun i => (Table.joint_left _ _ _ i).le
  exact fun j => (Table.joint_right _ _ _ j).le

end DswBreach.Cells
end
end

/- OffCount -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def frameOff (L : F[X]) (k : ℕ) := (frames L k).filter fun p => (baseC p).val ≠ 0

def offLocations (L : F[X]) (k r d : ℕ) : Finset (Location L k r d) := frameOff L k ×ˢ univ

lemma active_special {p : Frame L k} {u : V F r × V F r} {v : PairLabels F d}
    (hp : p ∈ frameOff L k) (hv : v ∈ selected z d T D a B p u id) :
    loc p u v ∈ exactOff z T D a B L k r d := by
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  have hh := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_univ _⟩,hc,hh.1,hh.2⟩

lemma singles_le (L D a B : F[X]) (T : Finset F[X]) (z d k r : ℕ) :
    (∑ p ∈ frameOff L k, ∑ u : V F r × V F r, (selected z d T D a B p u id).card) ≤
      (exactOff z T D a B L k r d).card := by
  rw [← sum_product']
  let S := ((frameOff L k) ×ˢ (univ : Finset (V F r × V F r))).sigma
    fun p => selected z d T D a B p.1 p.2 id
  have he : S.card ≤ (exactOff z T D a B L k r d).card := by
    refine card_le_card_of_injOn (fun p => loc p.1.1 p.1.2 p.2) ?_ ?_
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
      exact active_special (mem_product.mp h₁).1 h₂
    rintro ⟨⟨p,u⟩,v⟩ _ ⟨⟨q,x⟩,y⟩ _ h
    simp only [loc,Prod.mk.injEq] at h
    rw [h.1,h.2.1,h.2.2]
  unfold S at he
  rw [card_sigma] at he
  exact he

lemma distinct_spec {I J : Type} {U : Finset (I × J)} {p : (I × J) × (I × J)}
    (hp : p ∈ Table.distinctPairs U) : p.1 ∈ U ∧ p.2 ∈ U ∧ p.1.1 ≠ p.2.1 := by
  obtain ⟨h,hne⟩ := mem_filter.mp hp
  exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,hne⟩

lemma doubles_le (L D a B : F[X]) (T : Finset F[X]) (z d k r : ℕ) :
    (∑ p ∈ frameOff L k, ∑ u : V F r × V F r,
      (Table.distinctPairs (selected z d T D a B p u id)).card) ≤
      (separated z T D a B L k r d).card := by
  rw [← sum_product']
  let S := ((frameOff L k) ×ˢ (univ : Finset (V F r × V F r))).sigma
    fun p => Table.distinctPairs (selected z d T D a B p.1 p.2 id)
  have he : S.card ≤ (separated z T D a B L k r d).card := by
    refine card_le_card_of_injOn (fun p => (loc p.1.1 p.1.2 p.2.1,loc p.1.1 p.1.2 p.2.2)) ?_ ?_
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
      obtain ⟨hu₀,hv₀,hne⟩ := distinct_spec h₂
      have h₃ := (mem_product.mp h₁).1
      obtain ⟨hu,hu'⟩ := mem_filter.mp (active_special h₃ hu₀)
      obtain ⟨hv,hv'⟩ := mem_filter.mp (active_special h₃ hv₀)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,⟨hu',hv',rfl,hne⟩⟩
    rintro ⟨⟨p,u⟩,⟨v,w⟩⟩ _ ⟨⟨q,x⟩,⟨y,z⟩⟩ _ h
    simp only [loc,Prod.mk.injEq] at h
    rw [h.1.1,h.1.2.1,h.1.2.2,h.2.2.2]
  unfold S at he
  rw [card_sigma] at he
  exact he

lemma regular_eq (L D a B : F[X]) (T : Finset F[X]) (z H d k r : ℕ) :
    (∑ p ∈ frameOff L k, ∑ u : V F r × V F r, residual z H d T D a B p u) =
      (ordinary z T D a B (offLocations L k r d):ℝ)*(Fintype.card F:ℝ)^(4*H) := by
  rw [ordinary,offLocations,sum_filter,sum_product,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [residual,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  simp only [loc,Nat.cast_ite,Nat.cast_zero,Nat.cast_pow,mul_pow,← pow_mul]
  rw [show (H+H)*2 = 4*H by omega]
  split <;> simp


def overRows (L : F[X]) (k b r : ℕ)
    (f : Frame L k → Tag F b r → Tag F b r → ℝ) :=
  ∑ p ∈ frameOff L k, ∑ i ∈ testSet F b r, ∑ j ∈ testSet F b r, f p i j

lemma sum_rows (L : F[X]) (k b r : ℕ)
    (f : F[X] → F[X] → Frame L k → V F r × V F r → ℝ) :
    overRows L k b r (fun p i j => f i.1.val j.1.val p (i.2,j.2)) =
      ∑ a ∈ frequencies F (b-r), ∑ b' ∈ frequencies F (b-r),
        ∑ p ∈ frameOff L k, ∑ u : V F r × V F r, f a.val b'.val p u := by
  simp only [overRows,testSet,sum_product,Fintype.sum_prod_type]
  simp_rw [sum_comm (s := (univ : Finset (V F r))) (t := frequencies F (b-r))]
  simp_rw [sum_comm (s := frameOff L k) (t := frequencies F (b-r))]


lemma off_singles (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hm : b-r = d+1) (L : F[X]) (hτ : lossAt F (2*(d+k)) K) :
    overRows L k b r (fun p i j =>
      ((selected z d T D i.1.val j.1.val p (i.2,j.2) id).card:ℝ)) ≤
      ((b-r:ℕ):ℝ)*(K:ℝ)^3*(Fintype.card F:ℝ)^(2*(b-r)+k+2) := by
  rw [sum_rows L k b r (fun a B p u => ((selected z d T D a B p u id).card:ℝ))]
  have h := one_special (z := z) ht hd hr hm L hτ
  have hh := (sum_le_sum (s := frequencies F (b-r)) fun a _ =>
    sum_le_sum (s := frequencies F (b-r)) fun b' _ =>
      singles_le L D a.val b'.val T z d k r).trans h
  exact_mod_cast hh

lemma off_doubles (ht : ∀ P ∈ T, IsCoprime P D) (hd : D.Monic) (hr : D.natDegree = r)
    (hm : b-r = d+1) (L : F[X]) (hτ : lossAt F (2*(d+k)) K) :
    overRows L k b r (fun p i j =>
      ((Table.distinctPairs (selected z d T D i.1.val j.1.val p (i.2,j.2) id)).card:ℝ)) ≤
      ((b-r:ℕ):ℝ)*(K:ℝ)^5*(Fintype.card F:ℝ)^(2*(b-r)+4) := by
  rw [sum_rows L k b r (fun a B p u =>
    ((Table.distinctPairs (selected z d T D a B p u id)).card:ℝ))]
  have h := two_special (z := z) ht hd hr hm L hτ
  have hh := (sum_le_sum (s := frequencies F (b-r)) fun a _ =>
    sum_le_sum (s := frequencies F (b-r)) fun b' _ =>
      doubles_le L D a.val b'.val T z d k r).trans h
  exact_mod_cast hh

lemma off_regular (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hk : k ≤ d)
    (hm : b-r = d+1) (L : F[X]) (H : ℕ) (hτ : lossAt F (2*(k+(d+k))) K) :
    overRows L k b r (fun p i j =>
      residual z H d T D i.1.val j.1.val p (i.2,j.2)) ≤
      (K:ℝ)^4*(Fintype.card F:ℝ)^(2*d+2*(b-r)+4*H) := by
  rw [sum_rows L k b r (fun a B p u => residual z H d T D a B p u)]
  simp_rw [regular_eq,← sum_mul]
  rw [pow_add _ _ (4*H),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast finite_bound ht hd hr hk (offLocations L k r d) hm.le hτ

end DswBreach.Cells
end
end

/- OffTotal -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Cells
open DswBreach.Flags DswBreach.DualRows
variable {F : Type} [Field F]

open OddTwin OddTwin.Char3ReflectionEngine FruitG1.Cusp FruitG1.Dispersion
open FruitG1.LeftGram FruitG1.Selberg
variable {P Q D N a x y : F[X]} {k r z f H b : ℕ} {ψ : AddChar F ℂ}

variable {G B h μ ν u v : F[X]} {g : Mat F[X]} {m d n : ℕ} {s t : Fin k → F}


open FruitG1.Collapse
variable [Fintype F] {L : F[X]} {T : Finset F[X]} {K : ℕ}

def need (L : F[X]) (z H b k r d : ℕ) (T : Finset F[X]) (D : F[X]) :=
  overRows L k b r (excess z H d T D)

lemma combine (L : F[X]) (k b r : ℕ)
    (A B C D E : Frame L k → Tag F b r → Tag F b r → ℝ)
    {x y c d e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ p ∈ frameOff L k, ∀ i ∈ testSet F b r, ∀ j ∈ testSet F b r,
      A p i j ≤ B p i j + C p i j + x * D p i j + E p i j * y)
    (hc : overRows L k b r C ≤ c) (hd : overRows L k b r D ≤ d) (he : overRows L k b r E ≤ e) :
    overRows L k b r A ≤ overRows L k b r B + c + x*d + e*y := by
  apply le_trans (b := overRows L k b r B + overRows L k b r C +
    x * overRows L k b r D + overRows L k b r E * y)
  · simp only [overRows,mul_sum,sum_mul,← sum_add_distrib]
    exact sum_le_sum fun p hp => sum_le_sum fun i hi => sum_le_sum (h p hp i hi)
  exact add_le_add (add_le_add (add_le_add le_rfl hc)
    (mul_le_mul_of_nonneg_left hd hx)) (mul_le_mul_of_nonneg_right he hy)

def overhead (q K : ℝ) (z H b k r d : ℕ) :=
  K^4*q^(2*d+2*(b-r)+4*H) +
  4*(K*q^(z+H))*(K*q^(z+(H+H)))*(((b-r:ℕ):ℝ)*K^3*q^(2*(b-r)+k+2)) +
  ((b-r:ℕ):ℝ)*K^5*q^(2*(b-r)+4)*(K*q^(z+(H+H)))^2

lemma off_total (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hk : k ≤ d)
    (hm : b-r = d+1) (L : F[X]) (H : ℕ) (hτ : lossAt F (2*(k+(d+k))) K) :
    (∑ p ∈ frameOff L k, subtotal z H b r d T D p.2.val p.1.1 p.1.2) ≤
      need L z H b k r d T D + overhead (Fintype.card F) K z H b k r d := by
  have hn : lossAt F (2*(d+k)) K := fun f hf he => hτ f hf (by omega)
  have hc (P : F[X]) (hP : P ∈ T) := (ht P hP).2
  have hu (a : V F (b-r)) (ha : a ∈ frequencies F (b-r)) :
      (monicDivisors (normalize a.val)).card ≤ K := by
    have hh := freq_degree ha
    exact hτ _ (monic_normalize (mem_filter.mp ha).2).ne_zero (by rw [natDegree_normalize];omega)
  unfold overhead need
  rw [← add_assoc,← add_assoc]
  refine combine L k b r (contribution z H d T D) (excess z H d T D)
    _ _ _ (by positivity) (by positivity) ?_
    (off_regular ht hd hr hk hm L H hτ) (off_singles (z := z) hc hd hr hm L hn)
      (off_doubles (z := z) hc hd hr hm L hn)
  exact fun p _ _ hi _ hj => off_row ht hu p hi hj H d


lemma overhead_le {q K : ℝ} (hq : 1 ≤ q) (hK : 1 ≤ K)
    (hh : H ≤ z) (hb : r ≤ b) (he : f+2*r+1 = z+H+b) (hf : f = 2*z+k)
    (hd : d = z+r+k-H) (hm : k+b ≤ 2*z+m) :
    overhead q K z H b k r d ≤
      (1+5*((b-r:ℕ):ℝ))*K^7*q^(2*z+f+2*H+b+5+m) := by
  let n := 2*z+f+2*H+b+5+m
  let u := ((b-r:ℕ):ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have h₁ : K^4*q^(2*d+2*(b-r)+4*H) ≤ K^7*q^n := by
    exact mul_le_mul (pow_le_pow_right₀ hK (by decide : 4 ≤ 7))
      (pow_le_pow_right₀ hq (by unfold n;omega)) (by positivity) (by positivity)
  have h₂ : 4*(K*q^(z+H))*(K*q^(z+(H+H)))*(u*K^3*q^(2*(b-r)+k+2)) ≤
      4*u*(K^7*q^n) := by
    calc
      _ = 4*u*(K^5*q^((z+H)+(z+(H+H))+(2*(b-r)+k+2))) := by simp only [pow_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_right₀ hK (by decide : 5 ≤ 7))
          (pow_le_pow_right₀ hq (by unfold n;omega)) (by positivity) (by positivity)) (by positivity)
  have h₃ : u*K^5*q^(2*(b-r)+4)*(K*q^(z+(H+H)))^2 ≤ u*(K^7*q^n) := by
    calc
      _ = u*(K^7*q^((2*(b-r)+4)+(z+(H+H))*2)) := by rw [pow_add _ (2*(b-r)+4),pow_mul];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq (by unfold n;omega)) (by positivity)) hu
  unfold overhead
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans_eq
  change _ = (1+5*u)*K^7*q^n
  ring

lemma join_frames (L : F[X]) (k : ℕ) (f : Frame L k → ℝ) :
    (∑ s, ∑ t, ∑ g ∈ inbound L s t, f ⟨(s,t),g⟩) =
      (∑ p ∈ frameZero L k, f p) + ∑ p ∈ frameOff L k, f p := by
  rw [frameZero,frameOff,sum_filter_add_sum_filter_not (frames L k)
    (fun p => (baseC p).val = 0) f,frames,sum_sigma,Fintype.sum_prod_type]

lemma score_split (T : Finset F[X]) (ht : ∀ P ∈ T, P ∈ M F z)
    (hd : D.Monic) (hr : D.natDegree = r)
    (hψ : ψ ≠ 1) (hh : 0 < H) (hz : H ≤ z+r+k)
    (L : F[X]) (b : ℕ) :
    score (z := z) (k := k) L T (indices F b r (z+r+k-H)) (coeffSign F b r (z+r+k-H))
      (component ψ D b r H (z+r+k-H)) =
      (((Fintype.card F:ℝ)^r)⁻¹)^2 *
      ((∑ p ∈ frameZero L k, subtotal z H b r (z+r+k-H) T D p.2.val p.1.1 p.1.2) +
       ∑ p ∈ frameOff L k, subtotal z H b r (z+r+k-H) T D p.2.val p.1.1 p.1.2) := by
  rw [score_eq T ht hd hr hψ hh hz]
  exact congrArg (fun x => (((Fintype.card F:ℝ)^r)⁻¹)^2 * x)
    (join_frames L k fun p => subtotal z H b r (z+r+k-H) T D p.2.val p.1.1 p.1.2)


theorem grant (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hz : H ≤ z) (hK : 1 ≤ K) (hb : r ≤ b)
    (he : f+2*r+1 = z+H+b) (hf : f = 2*z+k)
    (hτ : lossAt F (2*(k+(z+r+k-H+k))) K) (L : F[X])
    (hm : k+b ≤ 2*z+m) (hH : b ≤ 2*H+m) :
    (∑ p ∈ frameZero L k, subtotal z H b r (z+r+k-H) T D p.2.val p.1.1 p.1.2) +
    (∑ p ∈ frameOff L k, subtotal z H b r (z+r+k-H) T D p.2.val p.1.1 p.1.2) ≤
      need L z H b k r (z+r+k-H) T D +
        (19+13*((b-r:ℕ):ℝ))*(K:ℝ)^7*(Fintype.card F:ℝ)^(2*z+f+2*H+b+5+m) := by
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hk : 1 ≤ (K:ℝ) := Nat.one_le_cast.mpr hK
  have hu := zero_total ht hd hr hz hK hb he hf hτ L
  have hv := off_total (b := b) ht hd hr (by omega) (by omega) L H hτ
  have hw := overhead_le hq hk hz hb he hf (d := z+r+k-H) rfl hm
  have h₁ := hu.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hk (by decide : 4 ≤ 7)) (by positivity))
    (pow_le_pow_right₀ hq (by omega : 2*z+f+2*H+b+1+(b-2*H) ≤ 2*z+f+2*H+b+5+m))
    (by positivity) (by positivity))
  apply (add_le_add h₁ (hv.trans (add_le_add le_rfl hw))).trans_eq
  ring

theorem corrected_reduction (ht : ∀ P ∈ T, P ∈ M F z ∧ IsCoprime P D)
    (hd : D.Monic) (hr : D.natDegree = r) (hz : H ≤ z) (hK : 1 ≤ K) (hb : r < b)
    (he : f+2*r+1 = z+H+b) (hf : f = 2*z+k)
    (hτ : lossAt F (2*(k+(z+r+k-H+k))) K) (L : F[X])
    (hm : k+b ≤ 2*z+m) (hH : b ≤ 2*H+m) (hh : 0 < H) (hψ : ψ ≠ 1)
    (E : Finset (F[X] × F[X])) (hE : E ⊆ T ×ˢ T) (hc : ∀ p ∈ E, IsCoprime p.1 p.2) :
    (∑ p ∈ E, ‖leftGram (p.1*p.2*L) (effective ψ p.1 p.2 D z H b f)‖) ≤
      (((Fintype.card F:ℝ)^r)⁻¹)^2 *
      (need L z H b k r (z+r+k-H) T D +
        (19+13*((b-r:ℕ):ℝ))*(K:ℝ)^7*(Fintype.card F:ℝ)^(2*z+f+2*H+b+5+m)) := by
  have hp (p : F[X] × F[X]) (h : p ∈ E) :
      p.1 ∈ M F z ∧ p.2 ∈ M F z ∧ IsCoprime p.1 p.2 ∧ IsCoprime (p.1*p.2) D := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hE h)
    exact ⟨(ht _ h₁).1,(ht _ h₂).1,hc p h,((ht _ h₁).2).mul_left (ht _ h₂).2⟩
  have h' : H ≤ z+r+k := by omega
  apply (corrected_bound hψ hd hr hb hh h' he hf (by omega) L T E hE hp).trans
  rw [score_split T (fun _ h => (ht _ h).1) hd hr hψ hh h']
  exact mul_le_mul_of_nonneg_left (grant ht hd hr hz hK hb.le he hf hτ L hm hH) (sq_nonneg _)

end DswBreach.Cells
end
end
