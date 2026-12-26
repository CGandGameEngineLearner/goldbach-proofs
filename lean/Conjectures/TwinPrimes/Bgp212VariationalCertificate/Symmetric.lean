import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Geometry
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Integrals

section
noncomputable section
namespace Bgp212
namespace MonoSym
variable {n : ℕ}

def digit : ℕ → Option ℕ
  | 0 => none
  | e+1 => some e

def bag (v : Fin n → ℕ) : Multiset ℕ :=
  ↑((List.ofFn v).filterMap digit)

lemma count_digit (e : ℕ) (l : List ℕ) :
    (l.filterMap digit).count e = l.count (e+1) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    cases k <;> simp only [List.filterMap_cons,digit] <;> simp [List.count_cons,ih]

lemma count_bag (v : Fin n → ℕ) (e : ℕ) :
    (bag v).count e = (List.ofFn v).count (e+1) := by
  simpa [bag] using count_digit e (List.ofFn v)

lemma len_digit (l : List ℕ) : (l.filterMap digit).length + l.count 0 = l.length := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    cases k <;> simp only [List.filterMap_cons,digit] <;> simp <;> omega

lemma zero_bag (v : Fin n → ℕ) :
    (bag v).card + (List.ofFn v).count 0 = n := by
  simpa [bag] using len_digit (List.ofFn v)

lemma bag_comp (v : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : bag (v ∘ σ) = bag v := by
  ext e
  rw [count_bag,count_bag,List.count_ofFn,List.count_ofFn,Finset.card_filter,Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if v i = e + 1 then 1 else 0)

lemma same_bag {u v : Fin n → ℕ} (h : bag u = bag v) :
    ∃ σ : Equiv.Perm (Fin n), u ∘ σ = v := by
  have hc (k : ℕ) : (List.ofFn v).count k = (List.ofFn u).count k := by
    cases k with
    | zero => have hu := zero_bag u; have hv := zero_bag v; rw [h] at hu; omega
    | succ e => rw [← count_bag,← count_bag,h]
  let f (k : ℕ) : {i // v i = k} ≃ {i // u i = k} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype,← List.count_ofFn,
      ← List.count_ofFn,hc])
  exact ⟨Equiv.ofFiberEquiv f, funext (Equiv.ofFiberEquiv_map f)⟩

def words (n : ℕ) (a : List ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => insert 0 (a.toFinset.image Nat.succ))).filter
    (fun v => bag v = ↑a)

lemma mem_words {a : List ℕ} {v : Fin n → ℕ} : v ∈ words n a ↔ bag v = ↑a := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  cases he : v i with
  | zero => simp
  | succ e =>
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨e,List.mem_toFinset.mpr ?_,rfl⟩
    change e ∈ (a : Multiset ℕ)
    rw [← Multiset.count_pos, ← h, count_bag, List.count_pos_iff]
    exact List.mem_ofFn.mpr ⟨i,he⟩

def pad (n : ℕ) (a : List ℕ) : Fin n → ℕ :=
  fun i => ((a.map Nat.succ)[i.val]?).getD 0

lemma pad_list (a : List ℕ) (h : a.length ≤ n) :
    List.ofFn (pad n a) = a.map Nat.succ ++ List.replicate (n-a.length) 0 := by
  induction n generalizing a with
  | zero =>
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ n ih =>
    cases a with
    | nil => simp [pad,List.ofFn_const,List.replicate_succ]
    | cons e es =>
      rw [List.ofFn_succ]
      simp only [List.map_cons,List.cons_append,List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact congrArg (List.cons (e+1)) (ih es (by simp_all))

lemma pad_bag (a : List ℕ) (h : a.length ≤ n) : bag (pad n a) = ↑a := by
  ext e
  rw [count_bag,pad_list a h,List.count_append]
  rw [List.count_map_of_injective a Nat.succ Nat.succ_injective]
  simp [List.count_replicate]

def value (v : Fin n → ℕ) (x : V n) := ∏ i, x i ^ v i

lemma mono_large (a : List ℕ) (i : ℕ) (x : V n) (hi : i ≤ n) (h : n < i+a.length) : mono a i x = 0 := by
  induction a generalizing i with
  | nil => simp at h; exact False.elim (by omega)
  | cons e es ih =>
    simp only [List.length_cons] at h
    by_cases h' : i < n
    · simp [mono,h',ih (i+1) (by omega) (by omega)]
    · simp [mono,h']

lemma mono_pad_aux (a : List ℕ) (x : V n) (m i : ℕ) (hi : i + m = n) (h : a.length ≤ m) :
    mono a i x = ∏ j : Fin m, x ⟨i+j.val,by omega⟩ ^ pad m a j := by
  induction a generalizing m i with
  | nil => simp [mono,pad]
  | cons e es ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      rw [mono, dif_pos (by omega), Fin.prod_univ_succ,
        ih m (i+1) (by omega) (by simp_all)]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hidx : (⟨i+1+j.val,by omega⟩ : Fin n) = ⟨i+j.succ.val,by omega⟩ := by
        ext; simp; omega
      rw [hidx]
      rfl

lemma mono_pad (a : List ℕ) (x : V n) (h : a.length ≤ n) :
    mono a 0 x = value (pad n a) x := by
  rw [mono_pad_aux a x n 0 (by omega) h]
  simp [value]

lemma value_comp (v : Fin n → ℕ) (x : V n) (σ : Equiv.Perm (Fin n)) :
    value v (x ∘ σ) = value (v ∘ σ.symm) x := by
  unfold value
  rw [← Equiv.prod_comp σ (fun i => x i ^ (v ∘ σ.symm) i)]
  simp

end MonoSym
end Bgp212
end
end

section
noncomputable section
namespace Bgp212
namespace MonoSym
variable {n : ℕ}

lemma count_word {v : Fin n → ℕ} {a : List ℕ} (h : bag v = ↑a) (e) :
    Fintype.card {i // v i = e+1} = a.count e := by
  rw [Fintype.card_subtype, ← List.count_ofFn, ← count_bag,h, Multiset.coe_count]

lemma stab_card {v : Fin n → ℕ} {a : List ℕ} (h : bag v = ↑a) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => v ∘ σ = v)).card =
      (n-a.length).factorial * repeats a := by
  rw [← Fintype.card_subtype,DomMulAct.stabilizer_card']
  have hv : Fintype.card {i // v i = 0} = n-a.length := by
    have hh := zero_bag v
    rw [h,Multiset.coe_card] at hh
    rw [Fintype.card_subtype,← List.count_ofFn]
    omega
  have hs : insert 0 (Finset.univ.image v) = insert 0 (a.toFinset.image Nat.succ) := by
    ext i
    cases i with
    | zero => simp
    | succ e =>
      have hh := count_bag v e
      rw [h,Multiset.coe_count] at hh
      simp [← List.count_pos_iff,hh,Finset.Nonempty]
  have hf : ∀ i, i ∉ Finset.univ.image v → (Fintype.card {j // v j = i}).factorial = 1 := by
    intro i hi
    rw [Fintype.card_subtype,← List.count_ofFn,List.count_eq_zero.mpr (by simpa using hi)]
    rfl
  rw [Finset.prod_subset (Finset.subset_insert 0 _) (fun i _ => hf i),hs,
    Finset.prod_insert (by simp), hv, Finset.prod_image Nat.succ_injective.injOn]
  simp only [repeats,count_word h]

lemma orbit_card {v w : Fin n → ℕ} {a : List ℕ} (h : bag v = ↑a) (h' : bag w = ↑a) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => v ∘ σ = w)).card =
      (n-a.length).factorial * repeats a := by
  obtain ⟨τ,rfl⟩ := same_bag (h.trans h'.symm)
  rw [← stab_card h]
  apply Finset.card_bij' (fun σ _ => σ * τ⁻¹) (fun σ _ => σ * τ)
  · intro σ hσ
    obtain ⟨_,hσ⟩ := Finset.mem_filter.mp hσ
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc,hσ]
    ext i; simp
  · intro σ hσ
    obtain ⟨_,hσ⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.Perm.coe_mul,← Function.comp_assoc,hσ]⟩
  · intro σ _; simp
  · intro σ _; simp

lemma sum_orbit {v : Fin n → ℕ} {a : List ℕ} (h : bag v = ↑a) (f : (Fin n → ℕ) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), f (v ∘ σ)) =
      (∑ w ∈ words n a, f w) * ((n-a.length).factorial * (repeats a : ℝ)) := by
  have hm (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) : v ∘ σ ∈ words n a := by
    rw [mem_words,bag_comp,h]
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro w hw
  rw [Finset.sum_congr rfl (g:=fun _ => f w) (fun i hi => congrArg f (Finset.mem_filter.mp hi).2),
    Finset.sum_const, orbit_card h (mem_words.mp hw), nsmul_eq_mul, Nat.cast_mul,mul_comm]

lemma symm_words (a : List ℕ) (x : V n) :
    symm a x = ∑ w ∈ words n a, value w x := by
  by_cases ha : a.length ≤ n
  · have hR : 0 < repeats a := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
    have hp : (0 : ℝ) < (n-a.length).factorial * (repeats a : ℝ) := by positivity
    unfold symm
    rw [div_eq_iff hp.ne', ← sum_orbit (pad_bag a ha) (fun w => value w x)]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun σ => by rw [mono_pad _ _ ha,value_comp]; rfl)
  · have hem : words n a = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      have hz := zero_bag v
      rw [mem_words.mp hv,Multiset.coe_card] at hz
      omega
    simp [symm,hem,mono_large a 0 _ (Nat.zero_le n) (by omega)]


end MonoSym
end Bgp212
end
end

section
noncomputable section
namespace Bgp212
namespace MonoSym
variable {n : ℕ}

def extWord (v : Fin n → ℕ) (i : ℕ) : Fin (n+1) → ℕ := Fin.snoc v i
def initWord (v : Fin (n+1) → ℕ) : Fin n → ℕ := Fin.init v

@[simp] lemma ext_init (v : Fin (n+1) → ℕ) : extWord (initWord v) (v (Fin.last n)) = v :=
  Fin.snoc_init_self v
@[simp] lemma init_ext (v : Fin n → ℕ) (i : ℕ) : initWord (extWord v i) = v :=
  Fin.init_snoc _ _
@[simp] lemma last_ext (v : Fin n → ℕ) (i : ℕ) : extWord v i (Fin.last n) = i :=
  Fin.snoc_last _ _

@[simp] lemma bag_ext_zero (v : Fin n → ℕ) : bag (extWord v 0) = bag v := by
  unfold bag
  rw [List.ofFn_succ',List.concat_eq_append,List.filterMap_append]
  simp [extWord,show List.filterMap digit [0] = [] by rfl]

@[simp] lemma bag_ext_succ (v : Fin n → ℕ) (e : ℕ) :
    bag (extWord v (e+1)) = e ::ₘ bag v := by
  unfold bag
  rw [List.ofFn_succ',List.concat_eq_append,List.filterMap_append]
  simp [extWord,digit]

lemma value_ext (v : Fin n → ℕ) (i : ℕ) (x : V n) (y : ℝ) :
    value (extWord v i) (append x y) = y^i * value v x := by
  rw [value, Fin.prod_univ_castSucc]
  simp [extWord,value,mul_comm]

lemma erase_word (a : List ℕ) (e : ℕ) (he : e ∈ a) (v : Fin n → ℕ) :
    extWord v (e+1) ∈ words (n+1) a ↔ v ∈ words n (a.erase e) := by
  rw [mem_words,bag_ext_succ,mem_words, ← Multiset.coe_erase]
  exact ⟨fun h => by rw [← h, Multiset.erase_cons_head],
    fun h => by rw [h, Multiset.cons_erase (by simpa)]⟩

def choices (a : List ℕ) := insert 0 (a.toFinset.image Nat.succ)

lemma last_choice {a : List ℕ} {u : Fin (n+1) → ℕ} (hu : u ∈ words (n+1) a) :
    u (Fin.last n) ∈ choices a :=
  (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) _

lemma split_word (a b : List ℕ) (i : ℕ)
    (hi : ∀ v : Fin n → ℕ, extWord v i ∈ words (n+1) a ↔ v ∈ words n b)
    (x : V n) (y : ℝ) :
    (∑ u ∈ words (n+1) a with u (Fin.last n) = i, value u (append x y)) =
      y^i * ∑ v ∈ words n b, value v x := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun v => extWord v i) initWord
    (fun v hv => Finset.mem_filter.mpr ⟨(hi v).mpr hv,last_ext v i⟩) ?_
    (fun v _ => init_ext v i) ?_ (fun v _ => (value_ext v i x y).symm)
  · intro u hu
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    rw [← hi,← he,ext_init]
    exact hu
  · intro u hu
    rw [← (Finset.mem_filter.mp hu).2,ext_init]

end MonoSym
end Bgp212
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212

variable {n : ℕ}
def shift (s t : FinMask212 n) : V n := fun i => if i ∈ s ∪ t then gap else 0
def room (s t : FinMask212 n) (W : ℝ) := W - ((s.card : ℝ) + t.card) * gap
def ceiling (s : FinMask212 n) := cap s.card - (s.card : ℝ)*gap
def cell (s : FinMask212 n) (C R : ℝ) := {x : V n | x ∈ simplex n R ∧ mass s x ≤ C}

lemma mass_shift (s t : FinMask212 n) (x : V n) :
    mass s (x + shift s t) = mass s x + (s.card : ℝ)*gap := by
  simp only [mass, Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  simp [shift, hi]

lemma total_shift (s t : FinMask212 n) (hst : Disjoint s t) (x : V n) :
    total (x + shift s t) = total x + ((s.card : ℝ) + t.card) * gap := by
  unfold total shift
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem _ _ (fun _ => gap), Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, Finset.card_union_of_disjoint hst, Nat.cast_add]

lemma aux_top (n : ℕ) :
    {x : V n | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) < top} =ᵐ[volume] simplex n top := by
  cases n with
  | zero => norm_num [simplex, top]
  | succ n => exact simplex_lt_ae (by omega) top

lemma strata_ae {D : Set (V n)} {W : ℝ}
    (hd : (D = univ ∧ W = top) ∨ (D = B n ∧ W = marginal)) (s t : FinMask212 n) :
    strata D s t =ᵐ[volume]
      {x : V n | (∀ i, shift s t i ≤ x i) ∧ total x ≤ W ∧ mass s x ≤ cap s.card} := by
  have hn : ∀ᵐ x : V n, ∀ i, x i ≠ gap := by
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact Measure.pi_hyperplane
      (fun _ : Fin n => (volume : Measure ℝ)) i gap
  have hw : W ≤ top := by
    rcases hd with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact le_rfl
    · norm_num [top,marginal]
  filter_upwards [hn, aux_top n] with x hx ht
  have hgap : 0 ≤ gap := by norm_num [gap]
  constructor
  · rintro ⟨⟨hD,hb,hT,hs,hc⟩,hy⟩
    refine ⟨fun i => ?_, ?_, hc⟩
    · unfold shift
      split
      next hi => exact (Finset.mem_filter.mp (Finset.union_subset hs hy hi)).2.le
      next => exact ((box_iff _).mp hb i).1
    · rcases hd with ⟨_,rfl⟩|⟨rfl,rfl⟩
      · exact hT.2.le
      · exact hD
  · rintro ⟨hl,hw',hc⟩
    have hp (i) : 0 ≤ x i :=
      le_trans (show 0 ≤ shift s t i by unfold shift; split <;> first | exact hgap | exact le_rfl) (hl i)
    have hu : total x ≤ top := hw'.trans hw
    have hL : s ∪ t ⊆ large x := by
      intro i hi
      have h : gap ≤ x i := by simpa [shift,hi] using hl i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne h (Ne.symm (hx i))⟩
    refine ⟨⟨?_, (box_iff x).mpr fun i => ⟨hp i, ?_⟩,
      ⟨Finset.sum_nonneg fun i _ => hp i, (ht.mpr ⟨hp,hu⟩).2⟩,
      (Finset.subset_union_left.trans hL),hc⟩, Finset.subset_union_right.trans hL⟩
    · rcases hd with ⟨rfl,_⟩|⟨rfl,rfl⟩
      · exact mem_univ _
      · exact hw'
    · have h1 : top ≤ 1 := by norm_num [top]
      exact (Finset.single_le_sum (f := x) (fun j _ => hp j) (Finset.mem_univ i)).trans (hu.trans h1)

lemma shift_integral {D : Set (V n)} {W : ℝ}
    (hd : (D = univ ∧ W = top) ∨ (D = B n ∧ W = marginal))
    (s t : FinMask212 n) (hst : Disjoint s t) (f : V n → ℝ) :
    (∫ x in strata D s t, f x) =
      ∫ x in cell s (ceiling s) (room s t W), f (x + shift s t) := by
  let S := {x : V n | (∀ i, shift s t i ≤ x i) ∧ total x ≤ W ∧ mass s x ≤ cap s.card}
  have he : (fun x => x + shift s t) ⁻¹' S = cell s (ceiling s) (room s t W) := by
    ext x
    simp only [mem_preimage, S, mem_ofPred_eq, Pi.add_apply, le_add_iff_nonneg_left,
      mass_shift, total_shift s t hst, cell, simplex, room, ceiling, le_sub_iff_add_le]
    unfold total
    tauto
  have h := (measurePreserving_add_right (volume : Measure (V n)) (shift s t)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (shift s t)).measurableEmbedding f S
  rw [he] at h
  rw [setIntegral_congr_set (strata_ae hd s t)]
  exact h.symm

lemma compact_cell (s : FinMask212 n) (C R : ℝ) : IsCompact (cell s C R) :=
  (compact_simplex n R).inter_right (isClosed_le (mass_cont s) continuous_const)

end Bgp212Simplex
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212
variable {n : ℕ}

/-- A positive dimensional group gives a radial density. In dimension zero
the radial law is a unit atom at zero, subject to the same radius test. -/
def block (s : FinMask212 n) (k : Fin n → ℕ) (U : ℝ) (f : ℝ → ℝ) : ℝ :=
  if s.card = 0 then if 0 ≤ U then f 0 else 0
  else
    let d := s.card + (∑ i ∈ s, k i) - 1
    ∫ a in Icc (0:ℝ) U, ((∏ i ∈ s, ((k i).factorial : ℝ)) / d.factorial * a^d) * f a

@[simp] theorem block_empty (k : Fin n → ℕ) (U : ℝ) (f : ℝ → ℝ) :
    block ∅ k U f = if 0 ≤ U then f 0 else 0 := by simp [block]

def coord (s : FinMask212 n) (i : Fin s.card) : Fin n := (s.equivFin.symm i).val

theorem sum_coord {α : Type*} [AddCommMonoid α] (s : FinMask212 n) (f : Fin n → α) :
    ∑ i, f (coord s i) = ∑ i ∈ s, f i :=
  (Equiv.sum_comp s.equivFin.symm (fun i : s => f i)).trans (Finset.sum_attach s f)

theorem prod_coord {α : Type*} [CommMonoid α] (s : FinMask212 n) (f : Fin n → α) :
    ∏ i, f (coord s i) = ∏ i ∈ s, f i :=
  (Equiv.prod_comp s.equivFin.symm (fun i : s => f i)).trans (Finset.prod_attach s f)

private lemma radial_convention {m : ℕ} (p : Fin m → ℕ) (U : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x in simplex m U, mon p x * f (total x)) =
      if m = 0 then if 0 ≤ U then f 0 else 0
      else ∫ a in Icc (0:ℝ) U, density p a * f a := by
  cases m with
  | zero =>
    rw [ite_eq_left rfl]
    by_cases h : 0 ≤ U
    · rw [ite_eq_left h]
      exact radial_zero p U h f
    · have he : simplex 0 U = ∅ := by ext x; simp [simplex,h]
      rw [ite_eq_right h, he]
      simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    exact radial p (by omega) U f hf

theorem block_integral (s : FinMask212 n) (k : Fin n → ℕ) (U : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x in simplex s.card U, mon (k ∘ coord s) x * f (total x)) = block s k U f := by
  rw [radial_convention _ _ _ hf]
  simp only [block, density, Function.comp_apply, sum_coord s k,
    prod_coord s (fun i => ((k i).factorial : ℝ))]

def labels (s : FinMask212 n) : (Fin s.card ⊕ Fin sᶜ.card) ≃ Fin n :=
  (Equiv.sumCongr s.equivFin.symm (sᶜ.equivFin.symm.trans
    (Equiv.subtypeEquivRight (fun i => Finset.mem_compl (s := s) (a := i))))).trans
    (Equiv.sumCompl (fun i => i ∈ s))

def merge (s : FinMask212 n) : V s.card × V sᶜ.card ≃ᵐ V n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s.card ⊕ Fin sᶜ.card => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) (labels s))

theorem merge_preserving (s : FinMask212 n) : MeasurePreserving (merge s) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin s.card ⊕ Fin sᶜ.card => ℝ)).symm.trans
    (volume_measurePreserving_piCongrLeft _ (labels s))

lemma merge_left (s : FinMask212 n) (z : V s.card × V sᶜ.card) (i : Fin s.card) :
    merge s z (coord s i) = z.1 i := by
  change merge s z (labels s (Sum.inl i)) = _
  unfold merge
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

lemma merge_right (s : FinMask212 n) (z : V s.card × V sᶜ.card) (i : Fin sᶜ.card) :
    merge s z (coord sᶜ i) = z.2 i := by
  change merge s z (labels s (Sum.inr i)) = _
  unfold merge
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

lemma mass_merge (s : FinMask212 n) (z : V s.card × V sᶜ.card) :
    mass s (merge s z) = total z.1 := by
  rw [mass, ← sum_coord]
  simp only [merge_left, total]

lemma total_merge (s : FinMask212 n) (z : V s.card × V sᶜ.card) :
    total (merge s z) = total z.1 + total z.2 := by
  rw [total, ← Finset.sum_add_sum_compl s, ← sum_coord s, ← sum_coord sᶜ]
  simp only [merge_left, merge_right, total]

lemma mon_merge (s : FinMask212 n) (k : Fin n → ℕ) (z : V s.card × V sᶜ.card) :
    mon k (merge s z) = mon (k ∘ coord s) z.1 * mon (k ∘ coord sᶜ) z.2 := by
  rw [mon, ← Finset.prod_mul_prod_compl s, ← prod_coord s, ← prod_coord sᶜ]
  simp only [merge_left, merge_right, mon, Function.comp_apply]

lemma nonneg_merge (s : FinMask212 n) (z : V s.card × V sᶜ.card) :
    (∀ i, 0 ≤ merge s z i) ↔ (∀ i, 0 ≤ z.1 i) ∧ ∀ i, 0 ≤ z.2 i := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [merge_left] using h (coord s i),
      fun i => by simpa only [merge_right] using h (coord sᶜ i)⟩
  · rintro ⟨h1,h2⟩ i
    obtain ⟨j,rfl⟩ := (labels s).surjective i
    cases j with
    | inl j => exact (merge_left s z j).symm ▸ h1 j
    | inr j => exact (merge_right s z j).symm ▸ h2 j

end Bgp212Simplex
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set
variable {n : ℕ}

/-- Decodes the zero-based list of positive exponents used by Bgp212.mono.
The conversion lemmas require that all entries fit into the ambient dimension. -/
def exps (n : ℕ) : List ℕ → ℕ → Fin n → ℕ
  | [], _ => 0
  | e::es, i =>
    if h : i < n then Pi.single ⟨i,h⟩ (e+1) + exps n es (i+1) else 0

lemma mon_mul (p q : Fin n → ℕ) (x : V n) :
    mon p x * mon q x = mon (p + q) x := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma mon_single (i : Fin n) (k : ℕ) (x : V n) :
    mon (Pi.single i k) x = x i ^ k := by
  rw [mon, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem mono_eq (a : List ℕ) (i : ℕ) (hi : i + a.length ≤ n) (x : V n) :
    Bgp212.mono a i x = mon (exps n a i) x := by
  induction a generalizing i with
  | nil => simp [Bgp212.mono, mon, exps]
  | cons e es ih =>
    simp only [List.length_cons] at hi
    have h : i < n := by omega
    rw [Bgp212.mono, dite_eq_left h, exps, dite_eq_left h, ← mon_mul, mon_single, ih _ (by omega)]

theorem mono_perm (a : List ℕ) (ha : a.length ≤ n) (σ : Equiv.Perm (Fin n)) (x : V n) :
    Bgp212.mono a 0 (x ∘ σ) = mon (exps n a 0 ∘ σ.symm) x := by
  rw [mono_eq a _ (by omega), mon, mon]
  rw [← Equiv.prod_comp σ (fun i => x i ^ (exps n a 0 ∘ σ.symm) i)]
  simp

lemma mon_scale (p : Fin n → ℕ) (x : V n) (c : ℝ) :
    mon p (fun i => c * x i) = c^(∑ i, p i) * mon p x := by
  simp only [mon, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

def value (p : Fin n → ℕ) (e : ℕ) (R : ℝ) : ℝ :=
  (∏ i, ((p i).factorial : ℝ)) * e.factorial * R ^ (n + (∑ i, p i) + e) /
    (n + (∑ i, p i) + e).factorial

lemma value_perm (p : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) (e : ℕ) (R : ℝ) :
    value (p ∘ σ) e R = value p e R := by
  unfold value
  simp only [Function.comp_apply, Equiv.sum_comp σ p, Equiv.prod_comp σ (fun i => ((p i).factorial : ℝ))]

theorem mono_pair_moment (a b : List ℕ) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (σ τ : Equiv.Perm (Fin n)) (e : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in simplex n R, Bgp212.mono a 0 (x ∘ σ) * Bgp212.mono b 0 (x ∘ τ) *
        (R - ∑ i, x i)^e) =
    value ((exps n a 0 ∘ σ.symm) + (exps n b 0 ∘ τ.symm)) e R := by
  simp_rw [mono_perm a ha, mono_perm b hb, mon_mul]
  exact simplex_moment _ _ _ hR

/-- Integrate one actual symmetric basis term without enumerating permutations. -/
theorem symm_moment (a : List ℕ) (ha : a.length ≤ n) (e : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in simplex n R, Bgp212.symm a x * (R - ∑ i, x i)^e) =
    (n.factorial : ℝ) * value (exps n a 0) e R /
      (((n-a.length).factorial : ℝ) * Bgp212.repeats a) := by
  simp only [Bgp212.symm, div_mul_eq_mul_div, Finset.sum_mul, mono_perm a ha]
  rw [integral_div, integral_finsetSum]
  · have h (σ : Equiv.Perm (Fin n)) :
        (∫ x in simplex n R, mon (exps n a 0 ∘ σ.symm) x * (R - ∑ i, x i)^e) =
        value (exps n a 0) e R := by
      rw [← value_perm (exps n a 0) σ.symm e R]
      exact simplex_moment _ _ _ hR
    simp_rw [h]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · intro σ _
    have h : Continuous (fun x : V n => mon (exps n a 0 ∘ σ.symm) x * (R - ∑ i, x i)^e) :=
      (mon_cont _).mul (by fun_prop)
    exact h.continuousOn.integrableOn_compact (compact_simplex _ _)

lemma symm_scale (a : List ℕ) (ha : a.length ≤ n) (x : V n) (c : ℝ) :
    Bgp212.symm a (fun i => c * x i) = c^(∑ i, exps n a 0 i) * Bgp212.symm a x := by
  simp only [Bgp212.symm, mono_perm a ha, mon_scale, Function.comp_apply]
  have hs (σ : Equiv.Perm (Fin n)) : (∑ i, exps n a 0 (σ.symm i)) =
      ∑ i, exps n a 0 i := Equiv.sum_comp σ.symm _
  simp_rw [hs]
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Full-simplex contribution of a single scaled witness term before cap restrictions. -/
theorem ev_moment (t : Bgp212.Term) (ht : t.shape.length ≤ n) :
    (∫ x in simplex n Bgp212.top, Bgp212.ev t x) =
      ((t.coeff : ℝ) * 5000^(t.pow + ∑ i, exps n t.shape 0 i)) *
        ((n.factorial : ℝ) * value (exps n t.shape 0) t.pow Bgp212.top /
          (((n-t.shape.length).factorial : ℝ) * Bgp212.repeats t.shape)) := by
  rw [← symm_moment t.shape ht t.pow Bgp212.top (by norm_num [Bgp212.top]),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Bgp212.ev, symm_scale t.shape ht x, Bgp212.total,
    show 1325 - 5000 * ∑ i, x i = 5000 * (Bgp212.top - ∑ i, x i) by
      unfold Bgp212.top; ring, mul_pow, pow_add]
  ring

end Bgp212Simplex
end
end

section
noncomputable section
namespace Bgp212
open MonoSym
variable {n : ℕ}

lemma symm_append (a : List ℕ) (x : V n) (y : ℝ) :
    symm a (append x y) = symm a x + ∑ e ∈ a.toFinset, y^(e+1) * symm (a.erase e) x := by
  simp_rw [symm_words]
  have hm (u : Fin (n+1) → ℕ) (hu : u ∈ words (n+1) a) :
      u (Fin.last n) ∈ choices a := last_choice hu
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun u => u (Fin.last n)) hm,
    choices,Finset.sum_insert (by simp),Finset.sum_image Nat.succ_injective.injOn]
  rw [split_word a a 0 (fun v => by simp [mem_words]) x y, pow_zero,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  exact split_word a (a.erase e) (e+1) (erase_word a e (List.mem_toFinset.mp he)) x y


end Bgp212
end
end

section
noncomputable section
namespace Bgp212
namespace MonoSym
variable {n : ℕ}

def fiber (a b : List ℕ) (v : Fin n → ℕ) :=
  ((words n a) ×ˢ (words n b)).filter (fun p => p.1 + p.2 = v)

lemma mem_fiber {a b : List ℕ} {v u w : Fin n → ℕ} :
    (u,w) ∈ fiber a b v ↔ (bag u = ↑a ∧ bag w = ↑b) ∧ u + w = v := by
  simp only [fiber,Finset.mem_filter,Finset.mem_product,mem_words]

lemma fiber_comp {v : Fin n → ℕ} (a b : List ℕ) (σ : Equiv.Perm (Fin n)) :
    (fiber a b v).card = (fiber a b (v ∘ σ)).card := by
  refine Finset.card_bij' (fun p _ => (p.1 ∘ σ, p.2 ∘ σ)) (fun p _ => (p.1 ∘ σ.symm, p.2 ∘ σ.symm))
    ?_ ?_ ?_ ?_
  · rintro ⟨u,w⟩ hp
    rcases mem_fiber.mp hp with ⟨⟨hu,hw⟩,rfl⟩
    simp only [mem_fiber,bag_comp,hu,hw,and_self,true_and]
    rfl
  · rintro ⟨u,w⟩ hp
    rcases mem_fiber.mp hp with ⟨⟨hu,hw⟩,hp⟩
    simp only [mem_fiber,bag_comp,hu,hw,and_self,true_and]
    change (u+w) ∘ σ.symm = v
    rw [hp]
    ext; simp
  · rintro ⟨u,w⟩ _; ext <;> simp
  · rintro ⟨u,w⟩ _; ext <;> simp

lemma ext_add (u w : Fin n → ℕ) (i j : ℕ) :
    extWord u i + extWord w j = extWord (u+w) (i+j) := by
  ext k
  cases k using Fin.lastCases <;> simp [extWord]

lemma fiber_zero (a b : List ℕ) (v : Fin n → ℕ) :
    (fiber a b (extWord v 0)).card = (fiber a b v).card := by
  have hz (u w : Fin (n+1) → ℕ) (hp : (u,w) ∈ fiber a b (extWord v 0)) :
      extWord (initWord u) 0 = u ∧ extWord (initWord w) 0 = w := by
    have h := congrFun (mem_fiber.mp hp).2 (Fin.last n)
    rw [Pi.add_apply,last_ext] at h
    have hu : u (Fin.last n) = 0 := by omega
    have hw : w (Fin.last n) = 0 := by omega
    exact ⟨hu ▸ ext_init u,hw ▸ ext_init w⟩
  have hm (u w : Fin n → ℕ) :
      (extWord u 0,extWord w 0) ∈ fiber a b (extWord v 0) ↔ (u,w) ∈ fiber a b v := by
    simp only [mem_fiber,bag_ext_zero,ext_add,zero_add]
    have h : Function.Injective (fun z : Fin n → ℕ => extWord z 0) :=
      Function.LeftInverse.injective (g:=initWord) (fun z => init_ext z 0)
    rw [h.eq_iff]
  refine Finset.card_bij' (fun p _ => (initWord p.1,initWord p.2))
    (fun p _ => (extWord p.1 0,extWord p.2 0)) ?_ ?_ ?_ ?_
  · rintro ⟨u,w⟩ hp
    rw [← hm,(hz u w hp).1,(hz u w hp).2]
    exact hp
  · rintro ⟨u,w⟩ hp; exact (hm _ _).mpr hp
  · rintro ⟨u,w⟩ hp; exact Prod.ext (hz u w hp).1 (hz u w hp).2
  · rintro ⟨u,w⟩ _; simp

lemma bag_add_le (u w : Fin n → ℕ) : (bag (u+w)).card ≤ (bag u).card + (bag w).card := by
  have h (v : Fin n → ℕ) : (bag v).card = ∑ i, if v i = 0 then 0 else 1 := by
    have h₀ := zero_bag v
    rw [List.count_ofFn,Finset.card_filter] at h₀
    have h₁ : ((∑ i, if v i = 0 then 0 else 1) + ∑ i, if v i = 0 then 1 else 0 : ℕ) = n := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl (g:=fun _ => (1:ℕ)) (fun i _ => by split <;> simp)).trans (by simp)
    omega
  rw [h,h,h,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply]
  split_ifs <;> omega

lemma fiber_pad (a b c : List ℕ) (h : c.length ≤ n) :
    (fiber a b (pad n c)).card = (fiber a b (pad c.length c)).card := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hv : bag (pad (n+1) c) = bag (extWord (pad n c) 0) := by
      rw [bag_ext_zero,pad_bag c h,pad_bag c (by omega)]
    obtain ⟨σ,hσ⟩ := same_bag hv
    rw [fiber_comp a b σ,hσ,fiber_zero,ih]

lemma fiber_fixed (a b c : List ℕ) (v : Fin n → ℕ) (h : bag v = ↑c) :
    (fiber a b v).card = (fiber a b (pad c.length c)).card := by
  have hl : c.length ≤ n := by
    have hh := zero_bag v
    rw [h,Multiset.coe_card] at hh
    omega
  obtain ⟨σ,hσ⟩ := same_bag (h.trans (pad_bag c hl).symm)
  rw [fiber_comp a b σ,hσ,fiber_pad a b c hl]


end MonoSym
end Bgp212
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212
variable {n : ℕ}

lemma merge_cell (s : FinMask212 n) (C R : ℝ) (z : V s.card × V sᶜ.card) :
    z ∈ (merge s) ⁻¹' cell s C R ↔
      z.1 ∈ simplex s.card (min C R) ∧ z.2 ∈ simplex sᶜ.card (R - total z.1) := by
  change ((∀ i, 0 ≤ merge s z i) ∧ total (merge s z) ≤ R) ∧ mass s (merge s z) ≤ C ↔
    ((∀ i, 0 ≤ z.1 i) ∧ total z.1 ≤ min C R) ∧ ((∀ i, 0 ≤ z.2 i) ∧ total z.2 ≤ R - total z.1)
  rw [nonneg_merge, total_merge, mass_merge, le_min_iff]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,ht⟩,hc⟩
    have hu : 0 ≤ total z.2 := Finset.sum_nonneg fun i _ => h2 i
    exact ⟨⟨h1,hc,by linarith⟩,h2,by linarith⟩
  · rintro ⟨⟨h1,hc,_⟩,h2,h⟩
    exact ⟨⟨⟨h1,h2⟩,by linarith⟩,hc⟩

theorem cell_split (s : FinMask212 n) (C R : ℝ) (f : V n → ℝ)
    (hf : IntegrableOn f (cell s C R)) :
    (∫ x in cell s C R, f x) =
      ∫ y in simplex s.card (min C R), ∫ z in simplex sᶜ.card (R - total y),
        f (merge s (y,z)) := by
  have hp := merge_preserving s
  have hm := (merge s).measurableEmbedding
  have hs := (merge s).measurable (compact_cell s C R).measurableSet
  have hgi := ((hp.integrableOn_comp_preimage hm).2 hf).integrable_indicator hs
  let g := ((merge s) ⁻¹' cell s C R).indicator (f ∘ merge s)
  rw [← hp.setIntegral_preimage_emb hm, ← integral_indicator hs]
  change (∫ z, g z ∂(volume.prod volume)) = _
  rw [integral_prod g hgi, ← integral_indicator (compact_simplex _ _).measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ simplex s.card (min C R)
  · rw [indicator_of_mem hy, ← integral_indicator (compact_simplex _ _).measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    unfold g
    by_cases hz : z ∈ simplex sᶜ.card (R - total y)
    · rw [indicator_of_mem ((merge_cell s C R (y,z)).mpr ⟨hy,hz⟩), indicator_of_mem hz]
      rfl
    · have h : (y,z) ∉ (merge s) ⁻¹' cell s C R :=
        fun h => hz ((merge_cell s C R (y,z)).mp h).2
      rw [indicator_of_notMem h, indicator_of_notMem hz]
  · rw [indicator_of_notMem hy]
    have h (z : V sᶜ.card) : (y,z) ∉ (merge s) ⁻¹' cell s C R :=
      fun h => hy ((merge_cell s C R (y,z)).mp h).1
    simp only [g, indicator_of_notMem (h _), integral_zero]

lemma inner_measurable (q : Fin n → ℕ) (R : ℝ) (H : ℝ → ℝ → ℝ)
    (hH : Measurable (Function.uncurry H)) :
    Measurable (fun a => ∫ z in simplex n (R-a), mon q z * H a (total z)) := by
  let S := {w : ℝ × V n | (∀ i, 0 ≤ w.2 i) ∧ total w.2 ≤ R - w.1}
  let G := fun w : ℝ × V n => mon q w.2 * H w.1 (total w.2)
  have hs : MeasurableSet S := by
    have h : MeasurableSet {w : ℝ × V n | ∀ i, 0 ≤ w.2 i} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
        ((measurable_pi_apply i).comp measurable_snd)
    exact h.inter (measurableSet_le (total_cont.measurable.comp measurable_snd)
      (measurable_const.sub measurable_fst))
  have hg : Measurable G :=
    ((mon_cont q).measurable.comp measurable_snd).mul
      (hH.comp (measurable_fst.prodMk (total_cont.measurable.comp measurable_snd)))
  have he : (fun a => ∫ z in simplex n (R-a), mon q z * H a (total z)) =
      (fun a => ∫ z, S.indicator G (a,z)) := by
    funext a
    rw [← integral_indicator (compact_simplex _ _).measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ simplex n (R-a)
    · rw [indicator_of_mem hz, indicator_of_mem (show (a,z) ∈ S from hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show (a,z) ∉ S from hz)]
  rw [he]
  exact (hg.indicator hs).stronglyMeasurable.integral_prod_right'.measurable

theorem lower_cell (s : FinMask212 n) (C R : ℝ) (k : Fin n → ℕ) (H : ℝ → ℝ → ℝ)
    (hH : Measurable (Function.uncurry H))
    (hi : IntegrableOn (fun x => mon k x * H (mass s x) (total x - mass s x)) (cell s C R)) :
    (∫ x in cell s C R, mon k x * H (mass s x) (total x - mass s x)) =
      block s k (min C R) (fun a => block sᶜ k (R-a) (H a)) := by
  let F := fun a => ∫ z in simplex sᶜ.card (R-a),
    mon (k ∘ coord sᶜ) z * H a (total z)
  have hF : Measurable F := inner_measurable _ _ _ hH
  have he : F = (fun a => block sᶜ k (R-a) (H a)) := by
    funext a
    exact block_integral _ _ _ _ (hH.comp (measurable_const.prodMk measurable_id))
  rw [← he, ← block_integral s k _ F hF, cell_split s C R _ hi]
  apply integral_congr_ae
  filter_upwards with y
  simp only [mon_merge, total_merge, mass_merge, add_sub_cancel_left, mul_assoc]
  rw [integral_const_mul]

end Bgp212Simplex
end
end

section
noncomputable section
namespace Bgp212
open MonoSym
variable {n : ℕ}

/-- Number of ordered exponent pairs adding to one fixed output word. -/
def mmulCoeff (a b c : List ℕ) : ℕ :=
  (fiber a b (pad c.length c)).card

/-- Sort strictly positive exponents after converting back to zero-based encoding. -/
def mmulSupport (a b : List ℕ) : Finset (List ℕ) :=
  (Finset.range (a.length+b.length+1)).biUnion (fun m =>
    ((words m a) ×ˢ (words m b)).image (fun p => (bag (p.1+p.2)).sort (· ≤ ·)))

namespace MonoSym
lemma supp_sorted {a b c : List ℕ} (h : c ∈ mmulSupport a b) :
    (c : Multiset ℕ).sort (· ≤ ·) = c := by
  obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp h
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hm
  rw [Multiset.sort_eq]

lemma supp_disj (a b : List ℕ) (n : ℕ) :
    (↑(mmulSupport a b) : Set (List ℕ)).PairwiseDisjoint (words n) := by
  intro c hc d hd hne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have he := (mem_words.mp hv).symm.trans (mem_words.mp hw)
  exact hne ((supp_sorted hc).symm.trans (by rw [he,supp_sorted hd]))

lemma supp_mem {a b : List ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)}
    (hp : p ∈ (words n a) ×ˢ (words n b)) :
    p.1+p.2 ∈ (mmulSupport a b).biUnion (words n) := by
  let v := p.1+p.2
  let c := (bag v).sort (· ≤ ·)
  have hc : bag v = ↑c := (Multiset.sort_eq _ _).symm
  have hl : c.length ≤ a.length+b.length := by
    have h := bag_add_le p.1 p.2
    rw [show p.1+p.2 = v from rfl,hc,mem_words.mp (Finset.mem_product.mp hp).1,
      mem_words.mp (Finset.mem_product.mp hp).2] at h
    simpa using h
  have hn : 0 < (fiber a b (pad c.length c)).card := by
    rw [← fiber_fixed a b c v hc]
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hn
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_biUnion.mpr ⟨c,?_,mem_words.mpr hc⟩
  refine Finset.mem_biUnion.mpr ⟨c.length, Finset.mem_range.mpr (by omega),?_⟩
  refine Finset.mem_image.mpr ⟨q,hq,?_⟩
  rw [he,pad_bag c le_rfl,← hc]

lemma value_add (u v : Fin n → ℕ) (x : V n) :
    value (u+v) x = value u x * value v x := by
  simp [value,pow_add,Finset.prod_mul_distrib]
end MonoSym

lemma symm_mul (a b : List ℕ) (x : V n) :
    symm a x * symm b x = ∑ c ∈ mmulSupport a b, (mmulCoeff a b c : ℝ) * symm c x := by
  simp_rw [symm_words]
  rw [Finset.sum_mul_sum,← Finset.sum_product']
  simp_rw [← value_add]
  have hm (p : (Fin n → ℕ) × (Fin n → ℕ)) (hp : p ∈ (words n a) ×ˢ (words n b)) :
      p.1+p.2 ∈ (mmulSupport a b).biUnion (words n) := supp_mem hp
  rw [← Finset.sum_fiberwise_of_maps_to' (g:=fun p : (Fin n → ℕ) × (Fin n → ℕ) => p.1+p.2) hm (fun v => value v x),
    Finset.sum_biUnion (supp_disj a b n)]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v hv
  rw [Finset.sum_const,nsmul_eq_mul]
  exact congrArg (fun k : ℕ => (k : ℝ) * value v x) (fiber_fixed a b c v (mem_words.mp hv))


end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MonoSym
variable {n : ℕ}

/-- Number of distinct assignments of shape c to n positions. -/
def nmon (c : List ℕ) (n : ℕ) :=
  if c.length ≤ n then n.factorial / ((n-c.length).factorial * repeats c) else 0

lemma words_card (n : ℕ) (c : List ℕ) : (words n c).card = nmon c n := by
  unfold nmon
  split
  next h =>
    let v := pad n c
    have hv : bag v = ↑c := pad_bag c h
    have hm : Set.MapsTo (fun σ : Equiv.Perm (Fin n) => v ∘ σ) ↑(Finset.univ : Finset (Equiv.Perm (Fin n))) ↑(words n c) := by
      intro σ _
      exact mem_words.mpr ((bag_comp v σ).trans hv)
    have hr := Finset.card_eq_sum_card_fiberwise hm
    rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
      Finset.sum_const_nat (s:=words n c) (fun w hw => orbit_card hv (mem_words.mp hw))] at hr
    have hR : 0 < repeats c := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
    rw [hr,Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) hR)]
  next h =>
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have hh := zero_bag v
    rw [mem_words.mp hv,Multiset.coe_card] at hh
    omega

/-- The raw fill count, before division by permutations of the output c. -/
def mmulFill (a b c : List ℕ) : ℕ :=
  (((words c.length a) ×ˢ (words c.length b)).filter
    (fun p => p.1+p.2 ∈ words c.length c)).card

lemma fill_eq (a b c : List ℕ) :
    mmulFill a b c = nmon c c.length * (fiber a b (pad c.length c)).card := by
  unfold mmulFill
  rw [← Finset.sum_card_fiberwise_eq_card_filter ((words c.length a) ×ˢ (words c.length b)) (words c.length c) (fun p => p.1+p.2)]
  change (∑ v ∈ words c.length c, (fiber a b v).card) = _
  rw [Finset.sum_const_nat (s:=words c.length c) (fun v hv => fiber_fixed a b c v (mem_words.mp hv)),words_card]

lemma nmon_pos (c : List ℕ) : 0 < nmon c c.length := by
  rw [← words_card]
  exact Finset.card_pos.mpr ⟨pad c.length c,mem_words.mpr (pad_bag c le_rfl)⟩

end Bgp212
end
end

section
noncomputable section
namespace Bgp212Simplex
open MeasureTheory Set Bgp212

variable {n : ℕ} {D : Set (V n)} {W : ℝ}

/-- With arbitrary shifts and budgets this also applies in the integer
coordinates used in unitI and unitM, with g = shiftU s t. -/
theorem lower_shifted_cell (s : FinMask212 n) (C R : ℝ) (g : V n) (p : Fin n → ℕ)
    (H : ℝ → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) :
    (∫ x in cell s C R, mon p (x+g) * H (mass s x) (total x - mass s x)) =
    ∑ k ∈ powers p, coeff p g k *
      block s k (min C R) (fun a => block sᶜ k (R - a) (H a)) := by
  have hc (k : Fin n → ℕ) :
      IntegrableOn (fun x => mon k x * H (mass s x) (total x - mass s x))
        (cell s C R) := by
    have h : Continuous (fun x => mon k x * H (mass s x) (total x - mass s x)) :=
      (mon_cont k).mul (hH.comp ((mass_cont s).prodMk (total_cont.sub (mass_cont s))))
    exact h.continuousOn.integrableOn_compact (compact_cell _ _ _)
  conv_lhs => simp only [mon_add, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (hc k).const_mul (coeff p g k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, lower_cell s _ _ k H hH.measurable (hc k)]

/-- Two-block lowering for the actual inclusion-exclusion strata. The total
budget is top on univ and marginal on B. The second radial budget depends
on the first mass. Either block can have dimension zero. -/
theorem lower_strata
    (hd : (D = univ ∧ W = top) ∨ (D = B n ∧ W = marginal))
    (s t : FinMask212 n) (hst : Disjoint s t) (p : Fin n → ℕ)
    (H : ℝ → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) :
    (∫ x in strata D s t, mon p x *
      H (mass s x - (s.card : ℝ)*gap) (total x - mass s x - (t.card : ℝ)*gap)) =
    ∑ k ∈ powers p, coeff p (shift s t) k *
      block s k (min (ceiling s) (room s t W))
        (fun a => block sᶜ k (room s t W - a) (H a)) := by
  have hb (x : V n) :
      total (x + shift s t) - mass s (x + shift s t) - (t.card : ℝ)*gap =
      total x - mass s x := by
    rw [total_shift _ _ hst, mass_shift]
    ring
  rw [shift_integral hd s t hst]
  conv_lhs =>
    simp only [hb]
    simp only [mass_shift, add_sub_cancel_right]
  exact lower_shifted_cell s _ _ _ p H hH

/-- Version phrased directly with Bgp212.moment. -/
theorem lower_moment
    (hd : (D = univ ∧ W = top) ∨ (D = B n ∧ W = marginal))
    (s t : FinMask212 n) (hst : Disjoint s t) (p : Fin n → ℕ)
    (H : ℝ → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) :
    moment D (fun u x => mon p x *
      H (mass u x - (u.card : ℝ)*gap) (total x - mass u x - (t.card : ℝ)*gap)) s t =
    ∑ k ∈ powers p, coeff p (shift s t) k *
      block s k (min (ceiling s) (room s t W))
        (fun a => block sᶜ k (room s t W - a) (H a)) :=
  lower_strata hd s t hst p H hH

/-- No large coordinates. The top group is the atom at a = 0. -/
theorem lower_strata_empty
    (hd : (D = univ ∧ W = top) ∨ (D = B n ∧ W = marginal))
    (t : FinMask212 n) (p : Fin n → ℕ) (H : ℝ → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) :
    (∫ x in strata D ∅ t, mon p x * H 0 (total x - (t.card : ℝ)*gap)) =
    ∑ k ∈ powers p, coeff p (shift ∅ t) k *
      block Finset.univ k (W - (t.card : ℝ)*gap) (H 0) := by
  have h := lower_strata hd ∅ t (by simp) p H hH
  have he : ceiling (∅ : FinMask212 n) = 0 := by simp [ceiling,cap]
  simp only [mass, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, he,
    room, zero_add, block_empty, Finset.compl_empty, le_min_iff, le_refl, true_and] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hr : 0 ≤ W - (t.card : ℝ) * gap
  · rw [ite_eq_left hr]
  · simp [block,hr]

/-- Explicit one-dimensional integral in positive ambient dimension. -/
theorem lower_empty_one_dim
    (hd : (D = univ ∧ W = top) ∨ (D = B n ∧ W = marginal)) (hn : 0 < n)
    (t : FinMask212 n) (p : Fin n → ℕ) (H : ℝ → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) :
    (∫ x in strata D ∅ t, mon p x * H 0 (total x - (t.card : ℝ)*gap)) =
    ∑ k ∈ powers p, coeff p (shift ∅ t) k *
      ∫ b in Icc (0:ℝ) (W - (t.card : ℝ)*gap), density k b * H 0 b := by
  rw [lower_strata_empty hd t p H hH]
  simp only [block, Finset.card_univ, Fintype.card_fin, hn.ne', ite_false, density]

def groupDensity (s : FinMask212 n) (k : Fin n → ℕ) (a : ℝ) : ℝ :=
  let d := s.card + (∑ i ∈ s, k i) - 1
  (∏ i ∈ s, ((k i).factorial : ℝ)) / d.factorial * a^d

lemma block_of_pos (s : FinMask212 n) (hs : 0 < s.card) (k : Fin n → ℕ) (U : ℝ) (f : ℝ → ℝ) :
    block s k U f = ∫ a in Icc (0:ℝ) U, groupDensity s k a * f a := by
  rw [block, ite_eq_right hs.ne']
  rfl

/-- Both groups have positive dimension. Negative upper bounds give empty intervals. -/
theorem lower_two_dim
    (hd : (D = univ ∧ W = top) ∨ (D = B n ∧ W = marginal))
    (s t : FinMask212 n) (hst : Disjoint s t) (hs : 0 < s.card) (hu : s.card < n) (p : Fin n → ℕ)
    (H : ℝ → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) :
    (∫ x in strata D s t, mon p x *
      H (mass s x - (s.card : ℝ)*gap) (total x - mass s x - (t.card : ℝ)*gap)) =
    ∑ k ∈ powers p, coeff p (shift s t) k *
      ∫ a in Icc (0:ℝ) (min (ceiling s) (room s t W)), groupDensity s k a *
        ∫ b in Icc (0:ℝ) (room s t W - a), groupDensity sᶜ k b * H a b := by
  have hc : 0 < sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  rw [lower_strata hd s t hst p H hH]
  simp_rw [block_of_pos s hs, block_of_pos sᶜ hc]

end Bgp212Simplex
end
end

section
noncomputable section
namespace Bgp212.SquareH
open Bgp212 MonoSym Finset

theorem symm_perm_shape {n : ℕ} {a b : List ℕ} (h : a.Perm b) (x : V n) :
    symm a x = symm b x := by
  have he : words n a = words n b := by
    ext v
    rw [mem_words,mem_words,Multiset.coe_eq_coe.mpr h]
  rw [symm_words,symm_words,he]

variable {n : ℕ}

/-- The contribution of output words whose marked position carries exponent r+1. -/
private def marked (r : ℕ) (a : List ℕ) (x : V n) (i : Fin n) : ℝ :=
  ∑ v ∈ words n (r::a) with v i = r+1, value v x

private lemma sum_marked (r : ℕ) (a : List ℕ) (x : V n) :
    ∑ i, marked r a x i = ((a.count r + 1 : ℕ) : ℝ) * symm (r::a) x := by
  simp only [marked,sum_filter]
  rw [sum_comm,symm_words,mul_sum]
  refine sum_congr rfl ?_
  intro v hv
  have hc := count_word (mem_words.mp hv) r
  rw [Fintype.card_subtype,List.count_cons_self] at hc
  rw [← sum_filter,sum_const,hc,nsmul_eq_mul]

private lemma marked_perm (r : ℕ) (a : List ℕ) (x : V n)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    marked r a (x ∘ σ) i = marked r a x (σ i) := by
  unfold marked
  refine sum_nbij' (fun v => v ∘ σ.symm) (fun v => v ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter,mem_words,bag_comp,Function.comp_apply,Equiv.symm_apply_apply] at hv ⊢
    exact hv
  · intro v hv
    simp only [mem_filter,mem_words,bag_comp,Function.comp_apply] at hv ⊢
    exact hv
  · intro v _; ext; simp
  · intro v _; ext; simp
  · intro v _; exact value_comp _ _ _

private lemma marked_last (r : ℕ) (a : List ℕ) (x : V n) (y : ℝ) :
    marked r a (append x y) (Fin.last n) = y^(r+1) * symm a x := by
  rw [marked,symm_words]
  apply split_word
  intro v
  simpa only [List.erase_cons_head] using
    (erase_word (r::a) r (List.mem_cons_self ..) v)

private lemma marked_step (r : ℕ) (a : List ℕ) (x : V n) (i : Fin n) :
    x i^(r+1) * symm a x =
      marked r a x i +
      ∑ t ∈ a.toFinset, marked (r+t+1) (a.erase t) x i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let σ := Equiv.swap (Fin.last n) i
    let u : V n := Fin.init (x ∘ σ)
    have hi : σ (Fin.last n) = i := Equiv.swap_apply_left _ _
    have he : append u (x i) = x ∘ σ := by
      have h : (x ∘ σ) (Fin.last n) = x i := congrArg x hi
      rw [← h]
      exact Fin.snoc_init_self (x ∘ σ)
    have hm (k : ℕ) (b : List ℕ) :
        marked k b x i = x i^(k+1) * symm b u := by
      have h := marked_perm k b x σ (Fin.last n)
      rw [hi,← he,marked_last] at h
      exact h.symm
    have hs := symm_perm a σ x
    rw [← he,symm_append] at hs
    rw [← hs,mul_add,mul_sum,hm]
    congr 1
    refine sum_congr rfl ?_
    intro t _
    rw [hm,← mul_assoc,← pow_add,show r+1+(t+1) = r+t+1+1 by omega]

private lemma single_power (r : ℕ) (x : V n) :
    symm [r] x = ∑ i, x i^(r+1) := by
  have he (i : Fin n) : x i^(r+1) = marked r [] x i := by
    simpa only [symm_nil,mul_one,List.toFinset_nil,sum_empty,add_zero] using
      marked_step r [] x i
  simp_rw [he]
  rw [sum_marked]
  simp

theorem p_mul {n : ℕ} (r : ℕ) (a : List ℕ) (x : V n) :
    symm [r] x * symm a x = ((a.count r + 1 : ℕ) : ℝ) * symm (r::a) x +
      ∑ t ∈ a.toFinset, ((a.count (r+t+1) + 1 : ℕ) : ℝ) * symm ((r+t+1)::a.erase t) x := by
  rw [single_power,sum_mul]
  simp_rw [marked_step]
  rw [sum_add_distrib,sum_marked,sum_comm]
  congr 1
  refine sum_congr rfl ?_
  intro t _
  rw [sum_marked,List.count_erase_of_ne (show r+t+1 ≠ t by omega)]

end Bgp212.SquareH
end
end

section
noncomputable section
namespace Bgp212
namespace MonoSym
variable {n : ℕ}

/-- Remove the chosen positive exponent. A zero means that the coordinate is unused. -/
def dropExp (a : List ℕ) : ℕ → List ℕ
  | 0 => a
  | e+1 => a.erase e

def paths (n : ℕ) (a b c : List ℕ) :=
  ((words n a) ×ˢ (words n b)).filter (fun p => p.1+p.2 ∈ words n c)

def piece (n : ℕ) (a b c : List ℕ) (i j : ℕ) :=
  (paths (n+1) a b c).filter (fun p => (p.1 (Fin.last n),p.2 (Fin.last n)) = (i,j))

lemma ex_word (a : List ℕ) (i : ℕ) (v : Fin n → ℕ) :
    extWord v i ∈ words (n+1) a ↔ i ∈ choices a ∧ v ∈ words n (dropExp a i) := by
  cases i with
  | zero => simp [choices,dropExp,mem_words]
  | succ e =>
    by_cases he : e ∈ a
    · rw [erase_word a e he]
      simp [choices,he,dropExp]
    · have hn : e+1 ∉ choices a := by simp [choices,he]
      simp only [hn,false_and,iff_false]
      exact fun hv => hn (by simpa using last_choice hv)

lemma paths_ext (a b c : List ℕ) (i j : ℕ) (u v : Fin n → ℕ) :
    (extWord u i, extWord v j) ∈ paths (n+1) a b c ↔
      i ∈ choices a ∧ j ∈ choices b ∧ i+j ∈ choices c ∧
      (u,v) ∈ paths n (dropExp a i) (dropExp b j) (dropExp c (i+j)) := by
  simp only [paths,Finset.mem_filter,Finset.mem_product,ext_add,ex_word]
  tauto

lemma piece_card (a b c : List ℕ) (hl : c.length = n+1) (i j : ℕ)
    (hi : i ∈ choices a) (hj : j ∈ choices b) :
    (piece n a b c i j).card =
      if i+j ∈ c.toFinset.image Nat.succ
      then mmulFill (dropExp a i) (dropExp b j) (dropExp c (i+j)) else 0 := by
  have hpiece (u v : Fin (n+1) → ℕ) (hp : (u,v) ∈ piece n a b c i j) :
      extWord (initWord u) i = u ∧ extWord (initWord v) j = v := by
    obtain ⟨hi',hj'⟩ := Prod.mk.inj (Finset.mem_filter.mp hp).2
    rw [← hi',← hj',ext_init,ext_init]; trivial
  have ht (u v : Fin (n+1) → ℕ) (hp : (u,v) ∈ piece n a b c i j) :
      i+j ∈ c.toFinset.image Nat.succ ∧
      (initWord u,initWord v) ∈ paths n (dropExp a i) (dropExp b j) (dropExp c (i+j)) := by
    have hp' : (extWord (initWord u) i,extWord (initWord v) j) ∈ paths (n+1) a b c := by
      rw [(hpiece _ _ hp).1,(hpiece _ _ hp).2]
      exact (Finset.mem_filter.mp hp).1
    obtain ⟨_,_,hm,hs⟩ := (paths_ext ..).mp hp'
    refine ⟨?_,hs⟩
    rcases Finset.mem_insert.mp hm with hz|hh
    · have hv := mem_words.mp (Finset.mem_filter.mp hs).2
      rw [hz,dropExp] at hv
      have he := zero_bag (initWord u + initWord v)
      rw [hv,Multiset.coe_card] at he
      omega
    · exact hh
  split
  next h =>
    have hlen : (dropExp c (i+j)).length = n := by
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
      rw [← heq,dropExp,List.length_erase_of_mem (List.mem_toFinset.mp he),hl]
      simp
    change _ = (paths (dropExp c (i+j)).length _ _ _).card
    rw [hlen]
    refine Finset.card_bij' (fun p _ => (initWord p.1,initWord p.2))
      (fun p _ => (extWord p.1 i,extWord p.2 j)) ?_ ?_ ?_ ?_
    · rintro ⟨u,v⟩ hp; exact (ht u v hp).2
    · rintro ⟨u,v⟩ hp
      refine Finset.mem_filter.mpr ⟨(paths_ext ..).mpr ⟨hi,hj,Finset.mem_insert_of_mem h,hp⟩,?_⟩
      simp
    · rintro ⟨u,v⟩ hp; exact Prod.ext (hpiece _ _ hp).1 (hpiece _ _ hp).2
    · rintro ⟨u,v⟩ _; simp
  next h =>
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    rintro ⟨u,v⟩ hp
    exact h (ht u v hp).1


end MonoSym
end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MonoSym

lemma mmulCoeff_eq (a b c : List ℕ) :
    mmulCoeff a b c = mmulFill a b c / nmon c c.length := by
  rw [fill_eq, Nat.mul_div_cancel_left _ (nmon_pos c)]
  rfl

lemma mmulFill_exact (a b c : List ℕ) :
    mmulFill a b c = nmon c c.length * mmulCoeff a b c :=
  fill_eq a b c

lemma mmulSupport_iff (a b c : List ℕ) :
    c ∈ mmulSupport a b ↔ (c : Multiset ℕ).sort (· ≤ ·) = c ∧ 0 < mmulCoeff a b c := by
  constructor
  · intro hc
    refine ⟨supp_sorted hc, ?_⟩
    obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hm
    have hh : bag (p.1+p.2) = ↑c := by rw [← he, Multiset.sort_eq]
    unfold mmulCoeff
    rw [← fiber_fixed a b c _ hh]
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  · rintro ⟨hc,hp⟩
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨d,hd,hw⟩ := Finset.mem_biUnion.mp (supp_mem hp)
    have hd' := mem_words.mp hw
    rw [he,pad_bag _ le_rfl] at hd'
    rwa [← hc, hd',supp_sorted hd]

lemma symm_mul_fill (a b : List ℕ) {n : ℕ} (x : V n) :
    symm a x * symm b x = ∑ c ∈ mmulSupport a b,
      ((mmulFill a b c / nmon c c.length : ℕ) : ℝ) * symm c x := by
  simp_rw [symm_mul,mmulCoeff_eq]



end Bgp212
end
end

section
noncomputable section
namespace Bgp212
open MonoSym
variable {n : ℕ}

/-- The positive-coordinate branch of fill, for a specified output shape.
The index i or j is the actual exponent including the possible zero. -/
lemma mmulFill_step (a b c : List ℕ) (hc : c ≠ []) :
    mmulFill a b c =
      ∑ i ∈ choices a, ∑ j ∈ choices b,
        if i+j ∈ c.toFinset.image Nat.succ
        then mmulFill (dropExp a i) (dropExp b j) (dropExp c (i+j)) else 0 := by
  let m := c.length-1
  have hl : c.length = m+1 := by
    have h := List.length_pos_iff.mpr hc
    omega
  change (paths c.length a b c).card = _
  rw [hl]
  let g := fun p : (Fin (m+1) → ℕ) × (Fin (m+1) → ℕ) => (p.1 (Fin.last m),p.2 (Fin.last m))
  have hg : Set.MapsTo g ↑(paths (m+1) a b c) ↑(choices a ×ˢ choices b) := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_product.mpr ⟨last_choice h1,last_choice h2⟩
  rw [Finset.card_eq_sum_card_fiberwise hg, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  exact piece_card a b c hl i j hi hj

lemma mmulFill_swap (a b c : List ℕ) : mmulFill a b c = mmulFill b a c := by
  unfold mmulFill
  refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    <;> rintro ⟨u,v⟩ hp <;> simpa [add_comm,and_comm] using hp

lemma mmulFill_perm {a a' b b' c c' : List ℕ} (ha : a.Perm a') (hb : b.Perm b')
    (hc : c.Perm c') : mmulFill a b c = mmulFill a' b' c' := by
  have hs (p q : List ℕ) (h : p.Perm q) (m : ℕ) : words m p = words m q := by
    ext v
    rw [mem_words,mem_words, Multiset.coe_eq_coe.mpr h]
  change (paths c.length a b c).card = (paths c'.length a' b' c').card
  rw [hc.length_eq]
  unfold paths
  simp only [hs a a' ha,hs b b' hb,hs c c' hc]

lemma words_nil_eq (n : ℕ) : words n [] = {0} := by
  ext v
  constructor
  · intro hv
    apply Finset.mem_singleton.mpr
    ext i
    simpa [Pi.zero_apply] using (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) i
  · intro hv
    rw [Finset.mem_singleton.mp hv,mem_words]
    exact pad_bag [] (Nat.zero_le n)

lemma mmulFill_nil_left (b c : List ℕ) :
    mmulFill [] b c = if (b : Multiset ℕ) = ↑c then nmon c c.length else 0 := by
  have hs : (((words c.length []) ×ˢ (words c.length b)).filter
      (fun p => p.1+p.2 ∈ words c.length c)) =
      if (b : Multiset ℕ) = ↑c then ({0} : Finset (Fin c.length → ℕ)) ×ˢ (words c.length c) else ∅ := by
    ext ⟨u,v⟩
    rw [words_nil_eq]
    by_cases h : (b : Multiset ℕ) = ↑c
    · simp [h,mem_words]; rintro hv rfl; simpa using hv
    · simp only [ite_eq_right h,Finset.notMem_empty,Finset.mem_filter,Finset.mem_product,Finset.mem_singleton,
        mem_words,iff_false]
      rintro ⟨⟨rfl,hv⟩,hv'⟩
      rw [zero_add] at hv'
      exact h (hv.symm.trans hv')
  rw [mmulFill,hs]
  split <;> simp [words_card]

lemma mmulFill_nil_right (a c : List ℕ) :
    mmulFill a [] c = if (a : Multiset ℕ) = ↑c then nmon c c.length else 0 := by
  rw [mmulFill_swap,mmulFill_nil_left]

lemma mmulFill_nil_out (a b : List ℕ) :
    mmulFill a b [] = if a = [] ∧ b = [] then 1 else 0 := by
  by_cases ha : a = []
  · subst a; simp [mmulFill_nil_left,nmon,repeats]
  have he : words 0 a = ∅ := by
    rw [← Finset.card_eq_zero,words_card,nmon,ite_eq_right (by simpa)]
  simp [mmulFill,ha,he]






end Bgp212
end
end
