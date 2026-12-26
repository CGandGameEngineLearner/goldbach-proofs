import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Cells

section
namespace Bgp212.SquareH
open B2

noncomputable def seriesAt (p : B2.Series) (w : ℝ) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * w ^ t.1).sum

theorem seriesAt_conv (p q : B2.Series) (w : ℝ) :
    seriesAt (B2.conv p q) w = seriesAt p w * seriesAt q w := by
  unfold seriesAt B2.conv
  rw [B2.sum_pairs, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x _
  rw [List.map_map, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y _
  simp only [Function.comp_def, Int.cast_mul, pow_add]
  ring

theorem seriesAt_scaleP (k : ℕ) (p : B2.Series) (w : ℝ) :
    seriesAt (B2.scaleP k p) w = (k : ℝ) * seriesAt p w := by
  unfold seriesAt B2.scaleP
  rw [List.map_map, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x _
  simp only [Function.comp_def, Int.cast_mul, Int.cast_natCast]
  ring

private def lowerP : Series → Series
  | [] => []
  | (0, _) :: p => lowerP p
  | (n+1, c) :: p => (n, c) :: lowerP p

private lemma lower_mass (p : Series) : massP (lowerP p) ≤ massP p := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih =>
    obtain ⟨n,c⟩ := t
    cases n <;> simp only [lowerP,massP,List.map_cons,List.sum_cons] at * <;> omega

private lemma lower_degree (p : Series) (n : ℕ) (hp : ∀ t ∈ p, t.1 < n+1) :
    ∀ t ∈ lowerP p, t.1 < n := by
  induction p with
  | nil => simp [lowerP]
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    have h := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
    have hk : k < n+1 := hp (k,c) (by simp)
    cases k with
    | zero => exact h
    | succ k =>
      rw [lowerP]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact Nat.lt_of_succ_lt_succ hk
      · exact h _ hmem

private lemma split_int (p : Series) (b : ℤ) :
    evalZ b p = atDigit 0 p + b * evalZ b (lowerP p) := by
  induction p with
  | nil => simp [evalZ, atDigit, lowerP]
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    cases k <;>
      simp only [evalZ, atDigit, lowerP, List.map_cons, List.sum_cons, ite_true,
        Nat.succ_ne_zero, ite_false, pow_zero, pow_succ] at * <;> rw [ih] <;> ring

private lemma split_real (p : Series) (w : ℝ) :
    seriesAt p w = (atDigit 0 p : ℝ) + w * seriesAt (lowerP p) w := by
  induction p with
  | nil => simp [seriesAt, atDigit, lowerP]
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    cases k <;>
      simp only [seriesAt, atDigit, lowerP, List.map_cons, List.sum_cons, ite_true,
        Nat.succ_ne_zero, ite_false, pow_zero, pow_succ, Int.cast_add, Int.cast_zero] at * <;>
      rw [ih] <;> ring

private lemma eval_zero (b : ℕ) (n : ℕ) (p : Series) (hp : ∀ t ∈ p, t.1 < n)
    (h : evalZ b p = 0) (hm : massP p < b) (w : ℝ) : seriesAt p w = 0 := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [seriesAt]
    | cons t p => exact (Nat.not_lt_zero _ (hp t (by simp))).elim
  | succ n ih =>
    rw [split_int] at h
    have hd : (b : ℤ) ∣ atDigit 0 p := by
      refine ⟨-evalZ b (lowerP p), ?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left h
    have hz : atDigit 0 p = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      rw [Int.natAbs_natCast]
      have ht := digit_bound 0 p
      rw [← Int.natCast_natAbs] at ht
      exact lt_of_le_of_lt (by exact_mod_cast ht) hm
    rw [hz, zero_add] at h
    have hb : (b : ℤ) ≠ 0 := by omega
    have ht := ih (lowerP p) (lower_degree p n hp)
      ((mul_eq_zero.mp h).resolve_left hb) ((lower_mass p).trans_lt hm)
    rw [split_real, hz, ht, Int.cast_zero, mul_zero, add_zero]

theorem encoded_zero (p : B2.Series) (h : B2.enc p = 0) (hm : B2.massP p < B2.radix)
    (w : ℝ) : seriesAt p w = 0 := by
  refine eval_zero radix ((p.map Prod.fst).sum + 1) p ?_ (by rwa [evalZ_enc]) hm w
  intro t ht
  exact Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map.mpr ⟨t,ht,rfl⟩))

end Bgp212.SquareH
end

section
noncomputable section
namespace Bgp212.B2
open MonoSym
variable {n : ℕ}

def massPair (u v : Fin n → ℕ) : ℕ := ∏ i, (u i+v i).factorial
def inner (b : List ℕ) (u : Fin n → ℕ) : ℕ := ∑ v ∈ words n b, massPair u v
def gram (a : List ℕ) (n : ℕ) (b : List ℕ) := ∑ u ∈ words n a, inner b u

lemma gram_comm (a b : List ℕ) (n : ℕ) : gram a n b = gram b n a := by
  unfold gram inner
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
    simp [massPair,add_comm]

lemma massPair_ext (u v : Fin n → ℕ) (i j : ℕ) :
    massPair (extWord u i) (extWord v j) = (i+j).factorial * massPair u v := by
  rw [massPair,Fin.prod_univ_castSucc]
  simp [extWord,massPair,mul_comm]

lemma inner_perm (b : List ℕ) (u : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    inner b (u ∘ σ) = inner b u := by
  symm
  refine Finset.sum_nbij' (fun v => v ∘ σ) (fun w => w ∘ σ.symm)
    (fun v hv => by simpa [mem_words,bag_comp] using (mem_words.mp hv))
    (fun v hv => by simpa [mem_words,bag_comp] using (mem_words.mp hv))
    (fun v _ => by ext; simp) (fun v _ => by ext; simp) ?_
  intro v _
  exact (Equiv.prod_comp σ (fun i => (u i + v i).factorial)).symm

lemma marked (a b : List ℕ) (x : ℕ) :
    (a.count x) * gram a (n+1) b =
      (n+1) * ∑ u ∈ words (n+1) a with u (Fin.last n) = x+1, inner b u := by
  let w := words (n+1) a
  have same (i : Fin (n+1)) :
      (∑ u ∈ w with u i = x+1, inner b u) =
      ∑ u ∈ w with u (Fin.last n) = x+1, inner b u := by
    let σ := Equiv.swap i (Fin.last n)
    refine Finset.sum_nbij' (fun u => u ∘ σ) (fun v => v ∘ σ)
      ?_ ?_ (fun v _ => by ext; simp [σ]) (fun v _ => by ext; simp [σ])
      (fun v _ => (inner_perm b v σ).symm)
    · intro v hv
      simpa [w,Finset.mem_filter,mem_words,bag_comp,σ] using hv
    · intro v hv
      simpa [w,Finset.mem_filter,mem_words,bag_comp,σ] using hv
  calc
    _ = ∑ u ∈ w, ∑ i : Fin (n+1), if u i = x+1 then inner b u else 0 := by
      rw [gram,Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have h := count_bag u x
      rw [mem_words.mp hu,Multiset.coe_count,List.count_ofFn] at h
      rw [← Finset.sum_filter, Finset.sum_const,smul_eq_mul,h]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_filter, same]; simp [w]

lemma split_last (a b : List ℕ) (i : ℕ)
    (hi : ∀ v : Fin n → ℕ, extWord v i ∈ words (n+1) a ↔ v ∈ words n b)
    (f : (Fin (n+1) → ℕ) → ℕ) :
    (∑ u ∈ words (n+1) a with u (Fin.last n) = i, f u) =
      ∑ v ∈ words n b, f (extWord v i) := by
  symm
  refine Finset.sum_nbij' (fun v => extWord v i) initWord
    (fun v hv => Finset.mem_filter.mpr ⟨(hi v).mpr hv,last_ext v i⟩) ?_
    (fun v _ => init_ext v i) ?_ (fun v _ => rfl)
  · intro u hu
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    rw [← hi,← he,ext_init]
    exact hu
  · intro u hu
    rw [← (Finset.mem_filter.mp hu).2,ext_init]

lemma inner_last (u : Fin n → ℕ) (x : ℕ) (b : List ℕ) :
    inner b (extWord u (x+1)) = (x+1).factorial * inner b u +
      ∑ y ∈ b.toFinset, (x+y+2).factorial * inner (b.erase y) u := by
  rw [inner,← Finset.sum_fiberwise_of_maps_to (g:=fun v => v (Fin.last n))
    (fun _ hv => last_choice hv),choices,Finset.sum_insert (by simp),
    Finset.sum_image Nat.succ_injective.injOn]
  congr 1
  · rw [split_last b b 0 (by simp [mem_words])]
    simp [massPair_ext,inner,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro y hy
    rw [split_last b (b.erase y) (y+1) (erase_word b y (List.mem_toFinset.mp hy))]
    simp [massPair_ext,inner,Finset.mul_sum,show x+1+(y+1)=x+y+2 by omega]

lemma gram_step (a b : List ℕ) (x n : ℕ) :
    gram (x::a) (n+1) b =
      (n+1) * ((x+1).factorial * gram a n b +
        ∑ y ∈ b.toFinset, (x+y+2).factorial * gram a n (b.erase y)) / (a.count x+1) := by
  have h := marked (n:=n) (x::a) b x
  rw [List.count_cons_self,split_last (x::a) a (x+1) (by intro v; simpa using erase_word (x::a) x (by simp) v)] at h
  simp_rw [inner_last,Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [Finset.sum_comm (s := words n a) (t := b.toFinset)] at h
  simp_rw [← Finset.mul_sum] at h
  conv_rhs => unfold gram
  rw [← h]
  exact (Nat.mul_div_cancel_left _ (by omega)).symm


end Bgp212.B2

namespace Bgp212.B2
open MonoSym
def Ordered (b : List ℕ) : Prop := b.Pairwise (· ≥ ·)
lemma fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ]

lemma cnt_eq (x : ℕ) (a : List ℕ) (ha : Ordered (x::a)) : cnt x a = a.count x := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    obtain ⟨h,h'⟩ := List.pairwise_cons.mp ha
    by_cases he : x=y
    · subst y
      rw [cnt,ite_eq_left rfl,ih h',List.count_cons_self]
    have hxy := h y (by simp)
    have hn : x ∉ y::a := by
      intro hin
      rcases List.mem_cons.mp hin with h|h
      · exact he h
      have := (List.pairwise_cons.mp h').1 x h
      omega
    rw [cnt,ite_eq_right he,List.count_eq_zero_of_not_mem hn]

lemma drop1_eq (x : ℕ) (a : List ℕ) : drop1 x a = a.erase x := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    rw [drop1,List.erase_cons]
    by_cases he : x=y
    · subst y; simp
    · simp [he,Ne.symm he,ih]

lemma distinctSum (f : List ℕ → ℕ) (b : List ℕ) (x prev : ℕ) (a : List ℕ)
    (h : Ordered a) (hp : prev ∉ a ∨ ∀ i ∈ a, prev ≥ i) :
    more f b x prev a = ∑ y ∈ a.toFinset.erase prev, (x+y+2).factorial * f (b.erase y) := by
  induction a generalizing prev with
  | nil => simp [more]
  | cons y a ih =>
    obtain ⟨hy,h'⟩ := List.pairwise_cons.mp h
    rw [more,ih y h' (Or.inr hy),List.toFinset_cons,fac_eq,drop1_eq,add_comm y x]
    by_cases he : y=prev
    · subst prev; rw [ite_eq_left rfl,zero_add,Finset.erase_insert_eq_erase]
    have hn : prev ∉ insert y a.toFinset := by
      simp only [Finset.mem_insert,List.mem_toFinset]
      rintro (hh|hh)
      · exact he hh.symm
      rcases hp with hp|hp
      · exact hp (List.mem_cons_of_mem y hh)
      have := hp y (by simp)
      have := hy prev hh
      omega
    rw [ite_eq_right he,Finset.erase_eq_of_notMem hn,
      ← Finset.add_sum_erase (insert y a.toFinset) _ (Finset.mem_insert_self ..),
      Finset.erase_insert_eq_erase]

lemma gram_empty (n : ℕ) : gram [] n [] = 1 := by
  have h : words n [] = {0} := by
    ext u
    rw [Finset.mem_singleton]
    refine ⟨fun hu => ?_,?_⟩
    · ext i
      simpa using (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 i)
    · rintro rfl
      simp [mem_words,bag,digit]
  simp [gram,inner,h,massPair]
lemma gram_no_dim (x : ℕ) (a b : List ℕ) : gram (x::a) 0 b = 0 := by
  have h : words 0 (x::a) = ∅ := by
    ext u
    simp only [mem_words,Finset.notMem_empty,iff_false]
    intro he
    have hc := congrArg Multiset.card he
    simp [bag] at hc
  simp [gram,h]

lemma noA_eq (n : ℕ) (a : List ℕ) (ha : Ordered a) : noA n a = gram a n [] := by
  induction a generalizing n with
  | nil => rw [noA,gram_empty]
  | cons x a ih =>
    cases n with
    | zero => simp [noA,gram_no_dim]
    | succ n =>
      rw [noA,cnt_eq x a ha,fac_eq,ih _ (List.pairwise_cons.mp ha).2,gram_step]
      simp [add_comm 1,mul_assoc]

theorem kernel_eq (a : List ℕ) (n : ℕ) (b : List ℕ) (ha : Ordered a)
    (hb : Ordered b) (hp : 0 ∉ b) : kernel a n b = gram a n b := by
  induction a generalizing n b with
  | nil => rw [kernel,noA_eq _ _ hb,gram_comm]
  | cons x a ih =>
    cases n with
    | zero => simp [kernel,gram_no_dim]
    | succ n =>
      have ha' : Ordered a := (List.pairwise_cons.mp ha).2
      rw [kernel,gram_step,cnt_eq x a ha]
      rw [fac_eq,distinctSum _ b x 0 b hb (Or.inl hp),
        Finset.erase_eq_of_notMem (by simpa using hp),Nat.add_sub_cancel,ih n _ ha' hb hp]
      have he (y : ℕ) : kernel a n (b.erase y) = gram a n (b.erase y) :=
        ih n _ ha' (List.Pairwise.erase y hb) (fun h => hp (List.mem_of_mem_erase h))
      simp_rw [he]

end Bgp212.B2
end
end

section
noncomputable section
namespace Bgp212.B2
open MonoSym
variable {n : ℕ}

/-- Product of the factorials of the actual positive exponents in a shape. -/
def shapeFac (c : List ℕ) := (c.map (fun e => (e+1).factorial)).prod

def groupedCoeff (a : List ℕ) (n : ℕ) (b : List ℕ) :=
  ∑ c ∈ mmulSupport a b, mmulCoeff a b c * nmon c n * shapeFac c

namespace Wt

def wt (v : Fin n → ℕ) := ∏ i, (v i).factorial
def W (a : List ℕ) (n : ℕ) (b : List ℕ) :=
  ∑ u ∈ words n a, ∑ v ∈ words n b, wt (u+v)

lemma wt_ext (u : Fin n → ℕ) (i : ℕ) : wt (extWord u i) = i.factorial * wt u := by
  rw [wt,Fin.prod_univ_castSucc]
  simp [extWord,mul_comm,wt]

lemma wt_shape {v : Fin n → ℕ} {c : List ℕ} (h : bag v = ↑c) : wt v = shapeFac c := by
  have hprod (l : List ℕ) : shapeFac (l.filterMap digit) = (l.map Nat.factorial).prod := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      cases k with
      | zero => rw [List.filterMap_cons_none (by rfl),ih]; simp
      | succ e =>
        rw [List.filterMap_cons_some (b:=e) (by rfl)]
        change (e+1).factorial * shapeFac (l.filterMap digit) = _
        rw [ih]; rfl
  have he : ((List.ofFn v).filterMap digit).Perm c := Multiset.coe_eq_coe.mp h
  have hperm := (he.map (fun e => (e+1).factorial)).prod_eq
  rw [shapeFac, ← hperm]
  change wt v = shapeFac ((List.ofFn v).filterMap digit)
  rw [hprod,List.map_ofFn,Fin.prod_ofFn]
  rfl

lemma W_eq_grouped (a : List ℕ) (n : ℕ) (b : List ℕ) : W a n b = groupedCoeff a n b := by
  rw [W,← Finset.sum_product']
  have hm (p : (Fin n → ℕ) × (Fin n → ℕ)) (hp : p ∈ (words n a) ×ˢ (words n b)) :
      p.1+p.2 ∈ (mmulSupport a b).biUnion (words n) := supp_mem hp
  rw [← Finset.sum_fiberwise_of_maps_to' (g:=fun p : (Fin n → ℕ) × (Fin n → ℕ) => p.1+p.2) hm wt,
    Finset.sum_biUnion (supp_disj a b n),groupedCoeff]
  refine Finset.sum_congr rfl ?_
  intro c _
  have HH (v : Fin n → ℕ) (hv : v ∈ words n c) :
      (∑ _p ∈ fiber a b v, wt v) = mmulCoeff a b c * shapeFac c := by
    rw [Finset.sum_const,smul_eq_mul,fiber_fixed a b c _ (mem_words.mp hv),wt_shape (mem_words.mp hv)]
    rfl
  change (∑ v ∈ words n c, ∑ _p ∈ fiber a b v, wt v) = _
  rw [Finset.sum_const_nat HH,words_card]; ring

lemma W_swap (a : List ℕ) (n : ℕ) (b : List ℕ) : W a n b = W b n a := by
  rw [W,W,Finset.sum_comm]
  simp [add_comm]

lemma W_nil (n : ℕ) : W [] n [] = 1 := by
  simp [W,words_nil_eq,wt]

lemma W_none (x : ℕ) (a b : List ℕ) : W (x::a) 0 b = 0 := by
  have hem : words 0 (x::a) = ∅ := by
    rw [← Finset.card_eq_zero,words_card,nmon,ite_eq_right (by simp)]
  simp [W,hem]

end Wt
end Bgp212.B2
end
end

section
namespace Bgp212.B2
open MonoSym
noncomputable section

def Valid (a : Row) : Prop := Ordered a.1 ∧ 0 ∉ a.1 ∧ ∀ x ∈ a.2, deg a.1 + x.1 ≤ 21
instance (a : Row) : Decidable (Valid a) := by unfold Valid Ordered; infer_instance

theorem valid_data : ∀ a ∈ data, Valid a := by decide +kernel

def termValue (a b : Term) : ℤ := a.coeff * b.coeff *
    weight (deg a.shape + deg b.shape) (a.pow + b.pow) * gram a.shape 45 b.shape

def byTerms (as bs : List Term) : ℤ :=
  (as.map fun a => (bs.map fun b => termValue a b).sum).sum

lemma expand_weight {d e : ℕ} (hs : d+e ≤ 42) (c : ℤ) :
    ((weights d).map (fun x => if e + x.1 = 42 then c * x.2 else 0)).sum =
      c * weight d e := by
  simp only [weights,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega)]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [ite_eq_right (by omega)]

lemma sum_interm (a b : Row) (ha : Valid a) (hb : Valid b) :
    atDigit 42 (interm a b) =
      ((expand a).map fun x => ((expand b).map fun y => termValue x y).sum).sum := by
  have hk : scalar a b = gram a.1 45 b.1 := kernel_eq a.1 _ b.1 ha.1 hb.1 hb.2.1
  unfold atDigit interm scaleP
  rw [List.map_map,conv,sum_pairs,conv,sum_pairs]
  simp only [expand,List.map_map,Function.comp_def,hk]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x hx
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y hy
  have hd : deg a.1+deg b.1 + (x.1+y.1) ≤ 42 := by
    have := ha.2.2 _ hx
    have := hb.2.2 _ hy
    omega
  have he := expand_weight hd (x.2*y.2)
  rw [termValue,← he,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro z _
  split <;> simp

lemma swap_lists {α β : Type} (as : List α) (bs : List β) (f : α → β → ℤ) :
    (as.map fun a => (bs.map fun b => f a b).sum).sum =
    (bs.map fun b => (as.map fun a => f a b).sum).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons,ih,List.sum_map_add]

lemma core_byTerms (as bs : List Row) (ha : ∀ a ∈ as, Valid a) (hb : ∀ b ∈ bs, Valid b) :
    core as bs = byTerms (as.flatMap expand) (bs.flatMap expand) := by
  rw [core,grams,atDigit,sum_pairs,byTerms,sum_pairs]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a h
  rw [sum_pairs]
  have he (b : Row) (h' : b ∈ bs) := sum_interm a b (ha a h) (hb b h')
  change (bs.map (fun b => atDigit 42 (interm a b))).sum = _
  rw [List.map_congr_left he]
  simp_rw [sum_pairs]
  exact swap_lists bs (expand a) (fun b x => ((expand b).map fun y => termValue x y).sum)

theorem input_eq : data.flatMap expand = corpus.flatten := by
  refine (List.map_injective_iff (f:=codeTerm)).mpr ?_ match_input
  rintro ⟨p,a,c⟩ ⟨q,b,d⟩ h
  simp only [codeTerm,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

theorem input_poly (x : V 45) : blocksU corpus x = (data.map (fun a => polyU (expand a) x)).sum := by
  have h : blocksU corpus x = polyU corpus.flatten x := by
    simp only [blocksU,polyU,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
  rw [h,← input_eq,polyU,sum_pairs]
  rfl



end
end Bgp212.B2
end

section
noncomputable section
namespace Bgp212.B2
open MonoSym
variable {n : ℕ}
lemma deg_word {v : Fin n → ℕ} {c : List ℕ} (h : bag v = ↑c) : deg c = ∑ i, v i := by
  have hd (l : List ℕ) : deg (l.filterMap digit) = l.sum := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      cases k with
      | zero => rw [List.filterMap_cons_none (by rfl),ih]; simp
      | succ e =>
        rw [List.filterMap_cons_some (b:=e) (by rfl)]
        simp only [deg,List.sum_cons,List.length_cons] at ih ⊢
        omega
  have he : ((List.ofFn v).filterMap digit).Perm c := Multiset.coe_eq_coe.mp h
  rw [deg,← he.sum_eq,← he.length_eq, ← Fin.sum_ofFn v]
  exact hd _

theorem deg_mmul {a b c : List ℕ} (hc : c ∈ mmulSupport a b) : deg c = deg a + deg b := by
  obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨⟨u,v⟩,hp,he⟩ := Finset.mem_image.mp hm
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
  have hh : bag (u+v) = ↑c := by rw [← he, Multiset.sort_eq]
  rw [deg_word hh,deg_word (mem_words.mp hu),deg_word (mem_words.mp hv)]
  simp [Finset.sum_add_distrib]


end Bgp212.B2
end
end

section
namespace Bgp212.B2
open MonoSym
noncomputable section

lemma read44_eq (p : Series) (hb : 2 * massP p < radix) :
    hRead (enc p) = atDigit 44 p := by
  rw [← evalZ_enc]
  exact read_signed 43 p hb

def hInterm (a b : Row) : Series :=
  scaleP (hScalar a b) (conv (conv a.2 b.2) (hWeights (deg a.1+deg b.1)))
def hGrams (as bs : List Row) : Series :=
  as.flatMap (fun a => bs.flatMap (hInterm a))

lemma h_enc_interm (a b : Row) : enc (hInterm a b) =
    enc a.2 * (enc b.2 * enc (hWeights (deg a.1+deg b.1)) * (hScalar a b : ℤ)) := by
  rw [← evalZ_enc,hInterm,eval_scaleP,eval_conv,eval_conv,
    evalZ_enc,evalZ_enc,evalZ_enc,mul_assoc,mul_assoc,mul_assoc]
lemma h_mass_interm (a b : Row) : massP (hInterm a b) =
    massP a.2 * (massP b.2 * massP (hWeights (deg a.1+deg b.1)) * hScalar a b) := by
  rw [hInterm,mass_scaleP,mass_conv,mass_conv,mul_assoc,mul_assoc,mul_assoc]
lemma h_enc_grams (as bs : List Row) : enc (hGrams as bs) = hPacked as bs := by
  rw [hGrams,enc_flat,hPacked]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a _
  rw [enc_flat,hFast]
  simp only [h_enc_interm,List.sum_map_mul_left]
lemma h_mass_grams (as bs : List Row) : massP (hGrams as bs) = hTotal as bs := by
  rw [hGrams,mass_flat,hTotal]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a _
  rw [mass_flat,hBound]
  simp only [h_mass_interm,List.sum_map_mul_left]

def hCore (as bs : List Row) := atDigit 44 (hGrams as bs)

theorem hSound {as bs : List Row} {value : ℤ} (h : HChecked as bs value) :
    hCore as bs = value := by
  rw [hCore,← read44_eq _ (by rw [h_mass_grams]; exact h.1),h_enc_grams,h.2]

lemma hCore_append (as cs bs : List Row) :
    hCore (as ++ cs) bs = hCore as bs + hCore cs bs := by
  simp only [hCore,atDigit,hGrams,List.flatMap_append,List.map_append,List.sum_append]

theorem hSound_chunks (cs : List (List Row × ℤ)) (bs : List Row)
    (h : ∀ c ∈ cs, HChecked c.1 bs c.2) :
    hCore (cs.map Prod.fst).flatten bs = (cs.map Prod.snd).sum := by
  induction cs with
  | nil => simp [hCore,atDigit,hGrams]
  | cons c cs ih =>
    rw [List.map_cons,List.flatten_cons,hCore_append,hSound (h c (by simp)),
      ih (fun w hw => h w (by simp [hw]))]
    simp

def HValid (a : Row) : Prop := Ordered a.1 ∧ 0 ∉ a.1 ∧ ∀ x ∈ a.2, deg a.1 + x.1 ≤ 22
instance (a : Row) : Decidable (HValid a) := by unfold HValid Ordered; infer_instance

theorem h_valid : ∀ a ∈ hdata, HValid a := by decide +kernel

def hTermValue (a b : Term) : ℤ := a.coeff * b.coeff *
    hWeight (deg a.shape + deg b.shape) (a.pow + b.pow) * gram a.shape 44 b.shape

def hByTerms (as bs : List Term) : ℤ :=
  (as.map fun a => (bs.map fun b => hTermValue a b).sum).sum

lemma h_expand_weight {d e : ℕ} (hs : d+e ≤ 44) (c : ℤ) :
    ((hWeights d).map (fun x => if e + x.1 = 44 then c * x.2 else 0)).sum =
      c * hWeight d e := by
  simp only [hWeights,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega)]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [ite_eq_right (by omega)]

lemma h_sum_interm (a b : Row) (ha : HValid a) (hb : HValid b) :
    atDigit 44 (hInterm a b) =
      ((expand a).map fun x => ((expand b).map fun y => hTermValue x y).sum).sum := by
  have hk : hScalar a b = gram a.1 44 b.1 := kernel_eq a.1 _ b.1 ha.1 hb.1 hb.2.1
  unfold atDigit hInterm scaleP
  rw [List.map_map,conv,sum_pairs,conv,sum_pairs]
  simp only [expand,List.map_map,Function.comp_def,hk]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x hx
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y hy
  have hd : deg a.1+deg b.1 + (x.1+y.1) ≤ 44 := by
    have := ha.2.2 _ hx
    have := hb.2.2 _ hy
    omega
  have he := h_expand_weight hd (x.2*y.2)
  rw [hTermValue,← he,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro z _
  split <;> simp

lemma hCore_byTerms (as bs : List Row) (ha : ∀ a ∈ as, HValid a) (hb : ∀ b ∈ bs, HValid b) :
    hCore as bs = hByTerms (as.flatMap expand) (bs.flatMap expand) := by
  rw [hCore,hGrams,atDigit,sum_pairs,hByTerms,sum_pairs]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a h
  rw [sum_pairs]
  have he (b : Row) (h' : b ∈ bs) := h_sum_interm a b (ha a h) (hb b h')
  change (bs.map (fun b => atDigit 44 (hInterm a b))).sum = _
  rw [List.map_congr_left he]
  simp_rw [sum_pairs]
  exact swap_lists bs (expand a) (fun b x => ((expand b).map fun y => hTermValue x y).sum)




end
end Bgp212.B2
end

section
namespace Bgp212.B2.L0
open MonoSym
noncomputable section

lemma read44_eq (p : Series) (hb : 2 * massP p < radix) :
    hRead (enc p) = atDigit 44 p := by
  rw [← evalZ_enc]
  exact read_signed 43 p hb

def hInterm (a b : Row) : Series :=
  scaleP (hScalar a b) (conv (conv a.2 b.2) (hWeights (deg a.1+deg b.1)))
def hGrams (as bs : List Row) : Series :=
  as.flatMap (fun a => bs.flatMap (hInterm a))

lemma h_enc_interm (a b : Row) : enc (hInterm a b) =
    enc a.2 * (enc b.2 * enc (hWeights (deg a.1+deg b.1)) * (hScalar a b : ℤ)) := by
  rw [← evalZ_enc,hInterm,eval_scaleP,eval_conv,eval_conv,
    evalZ_enc,evalZ_enc,evalZ_enc,mul_assoc,mul_assoc,mul_assoc]
lemma h_mass_interm (a b : Row) : massP (hInterm a b) =
    massP a.2 * (massP b.2 * massP (hWeights (deg a.1+deg b.1)) * hScalar a b) := by
  rw [hInterm,mass_scaleP,mass_conv,mass_conv,mul_assoc,mul_assoc,mul_assoc]
lemma h_enc_grams (as bs : List Row) : enc (hGrams as bs) = hPacked as bs := by
  rw [hGrams,enc_flat,hPacked]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a _
  rw [enc_flat,hFast]
  simp only [h_enc_interm,List.sum_map_mul_left]
lemma h_mass_grams (as bs : List Row) : massP (hGrams as bs) = hTotal as bs := by
  rw [hGrams,mass_flat,hTotal]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a _
  rw [mass_flat,hBound]
  simp only [h_mass_interm,List.sum_map_mul_left]

def hCore (as bs : List Row) := atDigit 44 (hGrams as bs)

theorem hSound {as bs : List Row} {value : ℤ} (h : HChecked as bs value) :
    hCore as bs = value := by
  rw [hCore,← read44_eq _ (by rw [h_mass_grams]; exact h.1),h_enc_grams,h.2]

lemma hCore_append (as cs bs : List Row) :
    hCore (as ++ cs) bs = hCore as bs + hCore cs bs := by
  simp only [hCore,atDigit,hGrams,List.flatMap_append,List.map_append,List.sum_append]

theorem hSound_chunks (cs : List (List Row × ℤ)) (bs : List Row)
    (h : ∀ c ∈ cs, HChecked c.1 bs c.2) :
    hCore (cs.map Prod.fst).flatten bs = (cs.map Prod.snd).sum := by
  induction cs with
  | nil => simp [hCore,atDigit,hGrams]
  | cons c cs ih =>
    rw [List.map_cons,List.flatten_cons,hCore_append,hSound (h c (by simp)),
      ih (fun w hw => h w (by simp [hw]))]
    simp

def hTermValue (a b : Term) : ℤ := a.coeff * b.coeff *
    hWeight (deg a.shape + deg b.shape) (a.pow + b.pow) * gram a.shape 44 b.shape

def hByTerms (as bs : List Term) : ℤ :=
  (as.map fun a => (bs.map fun b => hTermValue a b).sum).sum

lemma h_expand_weight {d e : ℕ} (hs : d+e ≤ 44) (c : ℤ) :
    ((hWeights d).map (fun x => if e + x.1 = 44 then c * x.2 else 0)).sum =
      c * hWeight d e := by
  simp only [hWeights,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega)]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [ite_eq_right (by omega)]

lemma h_sum_interm (a b : Row) (ha : HValid a) (hb : HValid b) :
    atDigit 44 (hInterm a b) =
      ((expand a).map fun x => ((expand b).map fun y => hTermValue x y).sum).sum := by
  have hk : hScalar a b = gram a.1 44 b.1 := kernel_eq a.1 _ b.1 ha.1 hb.1 hb.2.1
  unfold atDigit hInterm scaleP
  rw [List.map_map,conv,sum_pairs,conv,sum_pairs]
  simp only [expand,List.map_map,Function.comp_def,hk]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x hx
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y hy
  have hd : deg a.1+deg b.1 + (x.1+y.1) ≤ 44 := by
    have := ha.2.2 _ hx
    have := hb.2.2 _ hy
    omega
  have he := h_expand_weight hd (x.2*y.2)
  rw [hTermValue,← he,← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro z _
  split <;> simp

lemma hCore_byTerms (as bs : List Row) (ha : ∀ a ∈ as, HValid a) (hb : ∀ b ∈ bs, HValid b) :
    hCore as bs = hByTerms (as.flatMap expand) (bs.flatMap expand) := by
  rw [hCore,hGrams,atDigit,sum_pairs,hByTerms,sum_pairs]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a h
  rw [sum_pairs]
  have he (b : Row) (h' : b ∈ bs) := h_sum_interm a b (ha a h) (hb b h')
  change (bs.map (fun b => atDigit 44 (hInterm a b))).sum = _
  rw [List.map_congr_left he]
  simp_rw [sum_pairs]
  exact swap_lists bs (expand a) (fun b x => ((expand b).map fun y => hTermValue x y).sum)



end
end Bgp212.B2.L0
end

section
namespace Bgp212.B2
open Bgp212
noncomputable section

/- Sparse reverse contraction. Repeated indices cause their weights to be added.
   The digit index is 64*p+q, so the q constraint refers to a product, not a single factor. -/
abbrev Bi := List BiTerm
def slot (u : BiTerm) := 64*u.p + u.q
def tab (l : Bi) : Series := l.map fun u => (slot u,u.coeff)
def backwards (m : ℕ) (w : Bi) : Series := w.map fun h => (m+1-slot h,h.coeff)
def transfer (m : ℕ) (l r w : Bi) : Series :=
  conv (conv (tab l) (tab r)) (backwards m w)
def packet2 (b : ℕ) (l : Bi) := evalZ b (tab l)
def amount (l : Bi) := massP (tab l)
def extract (b m : ℕ) (z : ℤ) :=
  ((z + (b:ℤ)^(m+1)/2) / (b:ℤ)^(m+1)).bmod b

def triCheck (b m : ℕ) (l r w : Bi) (z : ℤ) : Prop :=
  (∀ u ∈ l, u.q ≤ 31) ∧ (∀ v ∈ r, v.q ≤ 31) ∧
  (∀ h ∈ w, h.q < 64 ∧ slot h ≤ m+1) ∧
  2*(amount l*amount r*amount w) < b ∧
  extract b m (packet2 b l * packet2 b r * evalZ b (backwards m w)) = z
instance (b m : ℕ) (l r w : Bi) (z : ℤ) : Decidable (triCheck b m l r w z) := by
  unfold triCheck; infer_instance

def linear2 (u v : BiTerm) (w : Bi) : ℤ :=
  (w.map fun h => if u.p+v.p=h.p ∧ u.q+v.q=h.q then h.coeff else 0).sum
def pair2 (l r w : Bi) : ℤ :=
  (l.map fun u => (r.map fun v => u.coeff*v.coeff * linear2 u v w).sum).sum

lemma transfer_eq (m : ℕ) (l r w : Bi) (hl : ∀ u ∈ l, u.q ≤ 31)
    (hr : ∀ v ∈ r, v.q ≤ 31) (hw : ∀ h ∈ w, h.q < 64 ∧ slot h ≤ m+1) :
    atDigit (m+1) (transfer m l r w) = pair2 l r w := by
  unfold atDigit transfer pair2
  rw [conv,sum_pairs,conv,sum_pairs]
  simp only [tab,backwards,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u hu
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro v hv
  rw [linear2,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro h hh
  have hq := hl _ hu
  have hr' := hr _ hv
  obtain ⟨he,hs⟩ := hw _ hh
  have hiff : slot u + slot v + (m+1 - slot h) = m+1 ↔
      u.p+v.p = h.p ∧ u.q+v.q = h.q := by unfold slot at *; omega
  simp only [hiff]
  split <;> simp

theorem triCheck_sound {b m : ℕ} {l r w : Bi} {z : ℤ}
    (h : triCheck b m l r w z) : pair2 l r w = z := by
  obtain ⟨hl,hr,hw,hb,hz⟩ := h
  have hb' : 2 * massP (transfer m l r w) < b := by
    rw [transfer,mass_conv,mass_conv]
    simpa only [amount,tab,massP,backwards,List.map_map,Function.comp_def] using hb
  rw [← transfer_eq m l r w hl hr hw,← read_signed m _ hb',transfer,eval_conv,eval_conv]
  exact hz

/-- On a fixed pair of shape rows, an arbitrary contraction with a summed-power
weight table is exact once triCheck succeeds. -/
theorem fixed_shapes {b m : ℕ} {l r w : Bi} {z : ℤ}
    {a c : List ℕ} (hl : ∀ u ∈ l, u.shape=a) (hr : ∀ v ∈ r, v.shape=c)
    (g : List ℕ → List ℕ → ℕ → ℕ → ℤ)
    (hw : ∀ u ∈ l, ∀ v ∈ r, linear2 u v w = g a c (u.p+v.p) (u.q+v.q))
    (h : triCheck b m l r w z) :
    (l.map (fun u => (r.map (fun v => u.coeff*v.coeff *
      g u.shape v.shape (u.p+v.p) (u.q+v.q))).sum)).sum = z := by
  rw [← triCheck_sound h, pair2]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u hu
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro v hv
  rw [hl u hu,hr v hv,hw u hu v hv]

end
end Bgp212.B2
end

section
namespace Bgp212.B2
noncomputable section
def ht (a : BiTerm) : Term := ⟨a.p,a.shape,a.coeff⟩
def ord (x y : Term) : Bool :=
  if deg x.shape != deg y.shape then decide (deg x.shape < deg y.shape)
  else if x.shape == y.shape then decide (x.pow ≤ y.pow)
  else decide (x.shape > y.shape)

def insertTerm (x : Term) : List Term → List Term
  | [] => [x]
  | y::ys => if x.shape == y.shape && x.pow == y.pow then
      ⟨x.pow,x.shape,x.coeff+y.coeff⟩::ys else x::y::ys

def fuse : ℕ → List Term → List Term → List Term
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | n+1, a::l, b::r =>
    if ord a b then a::fuse n l (b::r) else b::fuse n (a::l) r

lemma fuse_perm (n : ℕ) (l r : List Term) : (fuse n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => simp [fuse]
    | cons a l =>
      cases r with
      | nil => simp [fuse]
      | cons b r =>
        rw [fuse]
        split
        · exact (ih _ _).cons a
        · exact ((ih _ _).cons b).trans List.perm_middle.symm

def tsort : ℕ → List Term → List Term
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a::b::l =>
    let p := a::b::l
    fuse p.length (tsort n (p.take (p.length/2))) (tsort n (p.drop (p.length/2)))

lemma tsort_perm (n : ℕ) (l : List Term) : (tsort n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    rw [tsort]
    exact (fuse_perm _ _ _).trans (((ih _).append (ih _)).trans (List.Perm.of_eq (List.take_append_drop _ _)))

def reduceTerms (p : List Term) : List Term :=
  (tsort 12 p).foldr insertTerm []
def fullTerms := (compilePoly .full corpus.flatten).map ht

lemma eval_insertTerm {n : ℕ} (t : Term) (l : List Term) (x : V n) :
    polyU (insertTerm t l) x = evalU t x + polyU l x := by
  cases l with
  | nil => rfl
  | cons y l =>
    rw [insertTerm]
    split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      simp only [polyU,List.map_cons,List.sum_cons,evalU,Int.cast_add,h.1,h.2]
      ring
    · rfl

lemma reduce_eq {n : ℕ} (l : List Term) (x : V n) : polyU (reduceTerms l) x = polyU l x := by
  have h (s : List Term) : polyU (s.foldr insertTerm []) x = polyU s x := by
    induction s with
    | nil => rfl
    | cons t s ih => rw [List.foldr_cons,eval_insertTerm,ih]; rfl
  rw [reduceTerms,h]
  exact ((tsort_perm 12 l).map (fun t => evalU t x)).sum_eq

theorem h_input : (reduceTerms fullTerms).map codeTerm =
    (hdata.flatMap expand).map codeTerm := by decide +kernel

theorem h_run {n : ℕ} (x : V n) :
    polyU (hdata.flatMap expand) x =
      run (compilePoly .full corpus.flatten) x (1325-total x) 1 := by
  have hf : Function.Injective codeTerm := by
    rintro ⟨p,a,c⟩ ⟨q,b,d⟩ h
    simp only [codeTerm,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  rw [← (List.map_injective_iff.mpr hf) h_input, reduce_eq]
  simp [polyU,fullTerms,run,ht,evalU,BiTerm.eval,Function.comp_def]


end
end Bgp212.B2
end

section
namespace Bgp212.B2
open MonoSym
noncomputable section
abbrev Density := List ℕ → ℕ → ℕ → ℤ
def merged (f : Density) (a c : List ℕ) (p q : ℕ) : ℤ :=
  ∑ d ∈ mmulSupport a c, (mmulCoeff a c d : ℤ) * f d p q
def key (f : Density) (t : BiTerm) := t.coeff * f t.shape t.p t.q

lemma map_pair_key (f : Density) (u v : BiTerm) :
    ((pair u v).map (key f)).sum =
    u.coeff * v.coeff * merged f u.shape v.shape (u.p+v.p) (u.q+v.q) := by
  rw [pair,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset,merged,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp_def,key,mul_assoc]

theorem check_fold {b m : ℕ} {l r w : Bi} {z : ℤ}
    {a c : List ℕ} (f : Density)
    (hl : ∀ u ∈ l, u.shape=a) (hr : ∀ v ∈ r, v.shape=c)
    (hw : ∀ u ∈ l, ∀ v ∈ r, linear2 u v w = merged f a c (u.p+v.p) (u.q+v.q))
    (h : triCheck b m l r w z) :
    ((times l r).map (key f)).sum = z := by
  rw [times,sum_pairs]
  simp_rw [sum_pairs,map_pair_key]
  exact fixed_shapes hl hr (merged f) hw h

variable {n : ℕ}
def triDensity (s t : FinMask212 n) (k : ℕ) (d : ℤ) : Density :=
  fun a p _ => ∑ x ∈ words n a, Moments.unitTriZ 90 s t k d x p
def rectDensity (s t : FinMask212 n) : Density :=
  fun a p q => ∑ x ∈ words n a, Moments.unitStripZ 90 s t x p q

theorem packed_tri {b m : ℕ} {l r w : Bi} {z : ℤ}
    {a c : List ℕ} (s t : FinMask212 n) (k : ℕ) (d : ℤ)
    (hl : ∀ u ∈ l, u.shape=a) (hr : ∀ v ∈ r, v.shape=c)
    (hw : ∀ u ∈ l, ∀ v ∈ r, linear2 u v w =
      merged (triDensity s t k d) a c (u.p+v.p) (u.q+v.q))
    (h : triCheck b m l r w z) :
    foldTri s t k d (times l r) = z :=
  check_fold (triDensity s t k d) hl hr hw h

theorem packed_rect {b m : ℕ} {l r w : Bi} {z : ℤ}
    {a c : List ℕ} (s t : FinMask212 n)
    (hl : ∀ u ∈ l, u.shape=a) (hr : ∀ v ∈ r, v.shape=c)
    (hw : ∀ u ∈ l, ∀ v ∈ r, linear2 u v w =
      merged (rectDensity s t) a c (u.p+v.p) (u.q+v.q))
    (h : triCheck b m l r w z) :
    foldRect s t (times l r) = z :=
  check_fold (rectDensity s t) hl hr hw h


end
end Bgp212.B2
end
