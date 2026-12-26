import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Moments
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Numbers

section
noncomputable section
namespace Bgp212.UV

def applyT : List ℕ → (ℕ → ℤ) → ℕ → ℤ
  | [], f, u => f u
  | e :: es, f, u => ∑ i ∈ Finset.range (e+2),
      C3.stepWeight 82 (e+1) i * applyT es f (u+i)

end Bgp212.UV
end
end

section
namespace Bgp212.P3
open Bgp212.Moments

/- The coefficient of X^i is nonnegative. Evaluation at a large power of two,
   followed by two remainders, gives an arbitrary radPrefix sum of coefficients. -/
def radix : ℕ := 2^1664
def term (a t r i : ℕ) :=
  a^i * t^(r-i) * (Nat.factorial 90 / (i.factorial * (r-i).factorial))

def part (a t r p x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (p+1), term a t r i * x^i

def sumPart (a t d p x : ℕ) : ℕ → ℕ → ℕ
  | 0,r => part a t r p x
  | e+1,r => d^(e+1)*part a t r p x + (e+1)*sumPart a t d p x e (r+1)

def horner (X d : ℕ) : ℕ → ℕ → ℕ
  | 0,r => Nat.factorial 90 / r.factorial
  | e+1,r => d^(e+1)*(Nat.factorial 90 / r.factorial) + (e+1)*X*horner X d e (r+1)

def whole (a t d e r x : ℕ) : ℕ :=
  let X := a*x+t
  X^r * horner X d e r

lemma whole_succ (a t d e r x : ℕ) :
    whole a t d (e+1) r x =
      d^(e+1)*whole a t d 0 r x + (e+1)*whole a t d e (r+1) x := by
  simp only [whole,horner]
  ring

lemma split_factorial {r i : ℕ} (hi : i ≤ r) (hr : r ≤ 90) :
    Nat.factorial 90 / (i.factorial * (r-i).factorial) =
      r.choose i * (Nat.factorial 90 / r.factorial) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos i.factorial_pos (r-i).factorial_pos)
  rw [Nat.mul_div_cancel' ((Nat.factorial_mul_factorial_dvd_factorial hi).trans
    (Nat.factorial_dvd_factorial hr)),← mul_assoc, mul_comm _ (r.choose i),
    ← mul_assoc,Nat.choose_mul_factorial_mul_factorial hi,
    Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hr)]

lemma full_base (a t d r x : ℕ) (hr : r ≤ 90) :
    whole a t d 0 r x = part a t r r x := by
  simp only [whole,horner,part,add_pow,Finset.sum_mul,Nat.cast_id]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [term,split_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hr]
  ring

lemma part_mod (a t d r p x : ℕ) (hp : p ≤ r) (hr : r ≤ 90) :
    whole a t d 0 r x ≡ part a t r p x [MOD x^(p+1)] := by
  rw [full_base _ _ _ _ _ hr,part,part,
    ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hp)]
  have h : x^(p+1) ∣ ∑ i ∈ Finset.Ico (p+1) (r+1), term a t r i * x^i :=
    Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (Nat.pow_dvd_pow x (Finset.mem_Ico.mp hi).1) _
  simpa only [add_zero] using (Nat.ModEq.refl (∑ i ∈ Finset.range (p+1), term a t r i * x^i)).add
    (Nat.modEq_zero_iff_dvd.mpr h)

lemma whole_mod (a t d p e r x : ℕ) (hp : p ≤ r) (hr : r+e ≤ 90) :
    whole a t d e r x ≡ sumPart a t d p x e r [MOD x^(p+1)] := by
  induction e generalizing r with
  | zero => exact part_mod a t d r p x hp hr
  | succ e ih =>
    rw [whole_succ,sumPart]
    exact ((Nat.ModEq.refl _).mul (part_mod _ _ _ _ _ _ hp (by omega))).add
      ((Nat.ModEq.refl _).mul (ih _ (by omega) (by omega)))

lemma mod_one (a t d p e r x : ℕ) (hx : 1 < x) :
    sumPart a t d p x e r ≡ sumPart a t d p 1 e r [MOD x-1] := by
  have h : x ≡ 1 [MOD x-1] := by
    have h' : 1 + (x-1) ≡ 1 [MOD x-1] := Nat.add_mod_right _ _
    rwa [Nat.add_sub_of_le hx.le] at h'
  have hb (r : ℕ) : part a t r p x ≡ part a t r p 1 [MOD x-1] :=
    Nat.ModEq.sum (fun i _ => (Nat.ModEq.refl _).mul (h.pow i))
  induction e generalizing r with
  | zero => exact hb r
  | succ e ih =>
    rw [sumPart,sumPart]
    exact ((Nat.ModEq.refl _).mul (hb _)).add ((Nat.ModEq.refl _).mul (ih _))

lemma part_bound (a t d p e r x : ℕ) (hx : 0 < x) :
    sumPart a t d p x e r ≤ sumPart a t d p 1 e r * x^p := by
  have hb (r : ℕ) : part a t r p x ≤ part a t r p 1 * x^p := by
    rw [part,part,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [one_pow,mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  induction e generalizing r with
  | zero => exact hb r
  | succ e ih =>
    rw [sumPart,sumPart,add_mul (_ * _) (_ * _),mul_assoc,mul_assoc (e+1)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hb _)) (Nat.mul_le_mul_left _ (ih _))

lemma bound (a t d p e r : ℕ) (hp : p ≤ r) (hr : r+e ≤ 90) (he : e ≤ 45)
    (ht : a+t ≤ 1325) (hd : d ≤ 1325) :
    sumPart a t d p 1 e r ≤ 1325^(r+e) * Nat.factorial 90 * 46^e := by
  have hb (r : ℕ) (h : p ≤ r) (k : r ≤ 90) : part a t r p 1 ≤ 1325^r * Nat.factorial 90 := by
    calc
      _ ≤ part a t r r 1 := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
      _ ≤ _ := by
        rw [← full_base a t d r 1 k,whole,horner,mul_one]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left ht _) (Nat.div_le_self _ _)
  induction e generalizing r with
  | zero => simp only [sumPart,Nat.add_zero,pow_zero,mul_one]; exact hb r hp hr
  | succ e ih =>
    rw [sumPart]
    have hi := ih (r+1) (by omega) (by omega) (by omega)
    let y := 1325^(r+(e+1)) * Nat.factorial 90
    have h1 : d^(e+1) * part a t r p 1 ≤ y := by
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (hb r hp (by omega))).trans_eq ?_
      unfold y
      rw [pow_add]; ring
    have h2 : sumPart a t d p 1 e (r+1) ≤ y * 46^e := by
      rwa [show r+1+e=r+(e+1) by omega] at hi
    have h3 := Nat.add_le_add (h1.trans (Nat.le_mul_of_pos_right y (by positivity : 0 < 46^e)))
      (Nat.mul_le_mul he h2)
    exact h3.trans_eq (by unfold y; rw [pow_succ 46]; ring)

def radPrefix (a t d p e r : ℕ) : ℕ :=
  whole a t d e r radix % (1 <<< (1664*(p+1))) % (radix-1)

lemma prefix_eq (a t d p e r : ℕ) (hp : p ≤ r) (hr : r+e ≤ 90) (he : e ≤ 45)
    (ht : a+t ≤ 1325) (hd : d ≤ 1325) :
    radPrefix a t d p e r = sumPart a t d p 1 e r := by
  have h : 1 < radix := by decide +kernel
  have hsmall : sumPart a t d p 1 e r < radix - 1 := by
    refine (bound _ _ _ _ _ _ hp hr he ht hd).trans_lt ?_
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 1325) hr)) (Nat.pow_le_pow_right (by decide : 0 < 46) he)).trans_lt ?_
    decide +kernel
  have hx : sumPart a t d p radix e r < radix^(p+1) := by
    rw [pow_succ,mul_comm]
    exact (part_bound _ _ _ _ _ _ _ (by omega : 0 < radix)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) p))
  have hpow : 1 <<< (1664*(p+1)) = radix^(p+1) := by rw [Nat.shiftLeft_eq,one_mul,pow_mul]; rfl
  have hm : whole a t d e r radix % radix^(p+1) = sumPart a t d p radix e r % radix^(p+1) :=
    whole_mod _ _ _ _ _ _ _ hp hr
  have hm' : sumPart a t d p radix e r % (radix-1) = sumPart a t d p 1 e r % (radix-1) :=
    mod_one _ _ _ _ _ _ _ h
  rw [radPrefix,hpow,hm,Nat.mod_eq_of_lt hx,hm',Nat.mod_eq_of_lt hsmall]


end Bgp212.P3
end

section
namespace Bgp212.UV

/-- Allocate one multiplicity at a time. The two output lists inherit the order of
the distinct exponents. There is one branch per multiplicity, even for repeated entries. -/
def splitAux (a : List ℕ) : List ℕ → List (List ℕ × List ℕ)
  | [] => [([],[])]
  | e :: es =>
    let rest := splitAux a es
    let k := a.count e
    (List.range (k+1)).flatMap fun i =>
      rest.map fun p => (List.replicate i e ++ p.1, List.replicate (k-i) e ++ p.2)

def splits (a : List ℕ) := splitAux a a.dedup

abbrev Bag := Multiset ℕ
abbrev Pair := Bag × Bag
def key (p : List ℕ × List ℕ) : Pair := (↑p.1,↑p.2)

private def grow (e k i : ℕ) (p : Pair) : Pair :=
  (Multiset.replicate i e + p.1, Multiset.replicate (k-i) e + p.2)
private def keys (a es : List ℕ) : List Pair := (splitAux a es).map key

private lemma keys_cons (a : List ℕ) (e : ℕ) (es : List ℕ) :
    keys a (e::es) = (List.range (a.count e+1)).flatMap
      (fun i => (keys a es).map (grow e (a.count e) i)) := by
  simp only [keys,splitAux,List.map_flatMap,List.map_map,Function.comp_def,key,grow,
    ← Multiset.coe_add,Multiset.coe_replicate]

private lemma keys_mem (a es : List ℕ) (hn : es.Nodup) (p : Pair) :
    p ∈ keys a es ↔ ∀ x, p.1.count x + p.2.count x = if x ∈ es then a.count x else 0 := by
  induction es generalizing p with
  | nil =>
    change p ∈ [(0,0)] ↔ _
    simp only [List.mem_singleton, List.not_mem_nil, ite_false]
    constructor
    · rintro rfl x; simp
    · intro h
      apply Prod.ext
      · exact Multiset.ext.mpr fun x => by have := h x; simp only [Multiset.count_zero]; omega
      · exact Multiset.ext.mpr fun x => by have := h x; simp only [Multiset.count_zero]; omega
  | cons e es ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    rw [keys_cons,List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,hp⟩ x
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have h := (ih hn q).mp hq x
      have hi' := List.mem_range.mp hi
      by_cases hx : x = e
      · subst x
        simp only [he,ite_false] at h
        simp [grow]
        omega
      · simp [grow,Multiset.count_replicate,hx,Ne.symm hx,h]
    · intro hp
      have heq : p.1.count e + p.2.count e = a.count e := by simpa using hp e
      let q : Pair := (p.1.filter (· ≠ e), p.2.filter (· ≠ e))
      refine ⟨p.1.count e,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨q,?_,?_⟩⟩
      · apply (ih hn q).mpr
        intro x
        by_cases hx : x = e
        · subst x
          simp [q,he]
        · simpa [q,Multiset.count_filter,hx] using hp x
      · apply Prod.ext
        · apply Multiset.ext.mpr
          intro x
          by_cases hx : x = e
          · subst x; simp [grow,q]
          · simp [grow,q,Multiset.count_replicate,hx,Ne.symm hx]
        · apply Multiset.ext.mpr
          intro x
          by_cases hx : x = e
          · subst x
            simp [grow,q]
            omega
          · simp [grow,q,Multiset.count_replicate,hx,Ne.symm hx]

private lemma grow_inj (e k i : ℕ) : Function.Injective (grow e k i) := by
  intro p q h
  exact Prod.ext (add_left_cancel (congrArg Prod.fst h)) (add_left_cancel (congrArg Prod.snd h))

private lemma keys_nodup (a es : List ℕ) (hn : es.Nodup) : (keys a es).Nodup := by
  induction es with
  | nil => simp [keys,splitAux]
  | cons e es ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    have count (i) (p : Pair) (hp : p ∈ (keys a es).map (grow e (a.count e) i)) :
        p.1.count e = i := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have h := (keys_mem a es hn q).mp hq e
      simp only [he,ite_false] at h
      change (Multiset.replicate i e + q.1).count e = i
      rw [Multiset.count_add,Multiset.count_replicate,ite_eq_left rfl]
      omega
    rw [keys_cons,List.nodup_flatMap]
    refine ⟨fun i _ => (ih hn).map (grow_inj _ _ _),
      List.nodup_range.pairwise_of_forall_ne ?_⟩
    intro i hi j hj ne
    exact List.disjoint_left.mpr fun p pi pj => ne ((count i p pi).symm.trans (count j p pj))

lemma splits_nodup (a : List ℕ) : ((splits a).map key).Nodup :=
  keys_nodup a _ (List.nodup_dedup a)

lemma splits_spec (a : List ℕ) (p : Pair) :
    p ∈ (splits a).map key ↔ p.1 + p.2 = (a : Bag) := by
  rw [splits, ← keys, keys_mem _ _ (List.nodup_dedup a),Multiset.ext]
  simp only [Multiset.count_add, Multiset.coe_count,List.mem_dedup]
  exact forall_congr' fun x => by
    by_cases hx : x ∈ a
    · simp [hx]
    · simp [hx,List.count_eq_zero.mpr hx]

lemma deg_split {a b c : List ℕ} (h : (b,c) ∈ splits a) : deg b + deg c = deg a := by
  have e := (splits_spec a _).mp (List.mem_map_of_mem (f:=key) h)
  change (b : Bag) + (c : Bag) = (a : Bag) at e
  rw [Multiset.coe_add,Multiset.coe_eq_coe] at e
  simpa [deg] using (e.map Nat.succ).sum_eq




end Bgp212.UV
end

section
noncomputable section
namespace Bgp212.UV
open MonoSym

lemma nmon_exact (a : List ℕ) (n : ℕ) (hn : a.length ≤ n) :
    nmon a n * ((n-a.length).factorial * repeats a) = n.factorial := by
  let v := pad n a
  have hv : bag v = ↑a := pad_bag a hn
  have hm (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) : v ∘ σ ∈ words n a :=
    mem_words.mpr ((bag_comp v σ).trans hv)
  have h := Finset.card_eq_sum_card_fiberwise hm
  rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    Finset.sum_const_nat (s:=words n a) (fun w hw => orbit_card hv (mem_words.mp hw)),
    words_card] at h
  exact h.symm

theorem nmon_choose (a : List ℕ) (n : ℕ) :
    nmon a n = n.choose a.length * nmon a a.length := by
  by_cases h : a.length ≤ n
  · have hr : 0 < repeats a := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
    have h0 := nmon_exact a a.length le_rfl
    simp only [Nat.sub_self,Nat.factorial_zero,one_mul] at h0
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (n-a.length)) hr)
    rw [nmon_exact a n h, Nat.mul_comm _ (repeats a), ← Nat.mul_assoc, Nat.mul_assoc _ _ (repeats a),
      h0,Nat.choose_mul_factorial_mul_factorial h]
  · simp [nmon,h,Nat.choose_eq_zero_of_lt (not_le.mp h)]

lemma nmon_next (a : List ℕ) (s : ℕ) :
    (nmon a (s+1) : ℤ) = nmon a s + ∑ e ∈ a.toFinset, (nmon (a.erase e) s : ℤ) := by
  have h := A3.word_split (n:=s) a (fun _ => (1 : ℤ))
  rw [choices,Finset.sum_insert (by simp), Finset.sum_image Nat.succ_injective.injOn] at h
  simpa [words_card,dropExp] using h

lemma nmon_perm {a b : List ℕ} (h : a.Perm b) (s : ℕ) : nmon a s = nmon b s := by
  rw [← words_card,← words_card]
  congr 1
  ext p
  rw [mem_words,mem_words,Multiset.coe_eq_coe.mpr h]

lemma applyT_perm {a b : List ℕ} (h : a.Perm b) (f : ℕ → ℤ) (u : ℕ) :
    applyT a f u = applyT b f u := by
  induction h generalizing u with
  | nil => rfl
  | cons x h ih =>
    rw [applyT,applyT]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (ih _)
  | swap x y l =>
    simp only [applyT,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, show u + j + i = u + i + j by omega]
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)




end Bgp212.UV
end
end

section
noncomputable section
namespace Bgp212.UV
open B2 (Series conv evalZ massP)
def rad : ℕ := 2^1792

def step (e : ℕ) : Series := (List.range (e+2)).map
  (fun i => (i, C3.stepWeight 82 (e+1) i))
def packet : List ℕ → Series
  | [] => [(0,1)]
  | e::l => conv (step e) (packet l)
def polyAt (p : Series) (f : ℕ → ℤ) (u : ℕ) :=
  (p.map (fun z => z.2*f (u+z.1))).sum
lemma poly_conv (p q : Series) (f : ℕ → ℤ) (u : ℕ) :
    polyAt (conv p q) f u = polyAt p (polyAt q f) u := by
  rw [polyAt,conv,B2.sum_pairs]
  simp only [polyAt,List.map_map,Function.comp_def,mul_assoc,add_assoc,List.sum_map_mul_left]
lemma applyT_packet (a : List ℕ) (f : ℕ → ℤ) (u : ℕ) :
    applyT a f u = polyAt (packet a) f u := by
  induction a generalizing u with
  | nil => simp [packet,polyAt,applyT]
  | cons e a ih =>
    rw [packet,poly_conv,applyT]
    simp only [step,polyAt,List.map_map,Function.comp_def,← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range,ih]
lemma packet_bound {a : List ℕ} {z : ℕ × ℤ} (h : z ∈ packet a) : z.1 ≤ deg a := by
  induction a generalizing z with
  | nil => simp [packet] at h; subst z; simp [deg]
  | cons e a ih =>
    obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq1,rfl⟩ := List.mem_map.mp hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hh := ih hq1
    simp only [deg,List.map_cons,List.sum_cons,Nat.succ_eq_add_one] at hh ⊢
    have := List.mem_range.mp hi
    omega

def powerSum (b e : ℕ) : ℕ :=
  ((List.range (e+2)).map (fun i => (e+1).descFactorial i * 82^(e+1-i) * b^i)).sum
def powers (b : ℕ) : List ℕ → ℕ
  | [] => 1
  | e::l => powerSum b e * powers b l
lemma eval_step (b e : ℕ) : evalZ b (step e) = (powerSum b e : ℤ) := by
  simp only [evalZ,step,List.map_map,Function.comp_def,powerSum]
  simp only [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← A3.transWeight_spec,A3.transWeight]
lemma mass_step (e : ℕ) : massP (step e) = powerSum 1 e := by
  simp only [massP,step,List.map_map,Function.comp_def,powerSum,one_pow,mul_one,
    ← A3.transWeight_spec,A3.transWeight,Int.natAbs_natCast]
lemma eval_packet (b : ℕ) (a : List ℕ) : evalZ b (packet a) = (powers b a : ℤ) := by
  induction a with
  | nil => simp [packet,evalZ,powers]
  | cons e a ih => rw [packet,B2.eval_conv,eval_step,ih,powers,Nat.cast_mul]
lemma mass_packet (a : List ℕ) : massP (packet a) = powers 1 a := by
  induction a with
  | nil => simp [packet,massP,powers]
  | cons e a ih => rw [packet,B2.mass_conv,mass_step,ih,powers]

lemma sum_descend (b r : ℕ) :
    (∑ i ∈ Finset.range (r+1), r.descFactorial i * 82^(r-i) * b^i) = descend b r := by
  induction r with
  | zero => simp [descend]
  | succ r ih =>
    rw [Finset.sum_range_succ',descend,← ih,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right,pow_succ]
      ring
    · simp
lemma powerSum_eq (b e : ℕ) : powerSum b e = descend b (e+1) := by
  simp only [powerSum, ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact sum_descend b (e+1)
def fastPowers (b : ℕ) : List ℕ → ℕ
  | [] => 1
  | e::l => descend b (e+1) * fastPowers b l
lemma powers_fast (b : ℕ) (a : List ℕ) : powers b a = fastPowers b a := by
  induction a with
  | nil => rfl
  | cons e a ih => rw [powers,fastPowers,powerSum_eq,ih]


end Bgp212.UV
end
end

section
noncomputable section
namespace Bgp212.C3
open SquareH Bgp212Simplex

def isSquare (rs : List B2.Row) : Prop :=
  ∀ (n : ℕ) (x : V n) (w : ℝ), evalRows rs x w = (evalRows B2.hdata x w)^2

lemma price_perm (s t : FinMask212 44) (a b : List ℕ) (e : ℕ) (h : a.Perm b) :
    B2.shapePrice s t a e = B2.shapePrice s t b e := by
  have he : MonoSym.words 44 a = MonoSym.words 44 b := by
    ext p; rw [MonoSym.mem_words,MonoSym.mem_words,Multiset.coe_eq_coe.mpr h]
  rw [B2.shapePrice,B2.shapePrice,he]

lemma lift_price (s t : FinMask212 44) (rs : List B2.Row) (hr : isSquare rs) :
    lowerCellZ s t = rowsZ (B2.shapePrice s t) rs := by
  rw [← liftRows rs hr _ (price_perm s t)]
  unfold lowerCellZ piecesZ weighted weightedTerm B2.shapePrice B2.wordPrice
  by_cases h : s.card < 8
  · have hm (x y : ℤ) : x * (((s.card:ℤ)+1)*y) = ((s.card:ℤ)+1) * (x*y) :=
      mul_left_comm _ _ _
    simp only [h,ite_true,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hm,mul_add,mul_sub,List.sum_map_add,B2.sumMapSub,List.sum_map_mul_left]
  · simp only [h,ite_false]

theorem compact_row (b : ℕ) (hb : b ≤ 2) (rs : List B2.Row) (hr : isSquare rs) :
    lowerCellZ (head 44 1) (tail 44 1 b) = rowsZ (rowPrice b) rs := by
  rw [lift_price _ _ rs hr]
  have h : B2.shapePrice (head 44 1) (tail 44 1 b) = rowPrice b := by
    funext c e
    rw [shapePrice_eq _ _ (head_disj ..),head_card (by decide),tail_card (by omega)]
    rfl
  rw [h]

theorem compact_extract (b : ℕ) (hb : b ≤ 2) {W : ProfileFn} (hw : validProfile b W)
    {T : Table} (ht : validTable b T) (rs : List B2.Row) (hr : isSquare rs) (hv : validRows rs)
    (hm : 2 * massTotal W (fun i j => B2.massP (T i j)) b rs < B2.radix) :
    lowerCellZ (head 44 1) (tail 44 1 b) =
      (((packTotal W (fun i j => B2.enc (T i j)) b rs + (B2.radix:ℤ)^44/2) /
        (B2.radix:ℤ)^44).bmod B2.radix) := by
  rw [compact_row b hb rs hr,extracted b hb hw ht rs hv hm]

end Bgp212.C3
end
end

section
namespace Bgp212.P3
open Bgp212.Moments

lemma part_cast (a t p q : ℕ) :
    (part a t (p+q+2) p 1 : ℤ) = baseZ 90 a t p q := by
  simp only [part,term,one_pow,mul_one,Nat.cast_sum,Int.natCast_mul,Int.natCast_pow,
    baseZ,pairZ]

lemma sumPart_cast (a t d p q e : ℕ) (R : ℤ) (h : R-d-a = t) :
    (sumPart a t d p 1 e (p+q+2) : ℤ) = triZ 90 R d a p q e := by
  induction e generalizing q with
  | zero => rw [sumPart,triZ,h,part_cast]
  | succ e ih =>
    rw [sumPart,triZ,h,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow,
      Int.natCast_add, Int.natCast_one,part_cast,show p+q+2+1 = p+(q+1)+2 by omega,ih]

lemma whole_atom (t d e q : ℕ) (R : ℤ) (h : R-d = t) :
    (whole 0 t d e (q+1) 0 : ℤ) = atomZ 90 R d q e := by
  have hb (i : ℕ) : (whole 0 t d 0 (i+1) 0 : ℤ) = (R-d)^(i+1) * hZ 90 (i+1) := by
    simp only [whole,horner,zero_mul,zero_add,Int.natCast_mul,Int.natCast_pow,hZ,h]
  induction e generalizing q with
  | zero => rw [atomZ,hb]
  | succ e ih =>
    rw [whole_succ, atomZ,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow,
      Int.natCast_add, Int.natCast_one,hb, ih]

lemma base_zero (t : ℤ) (p q : ℕ) :
    baseZ 90 0 t p q = t^(p+q+2) * hZ 90 (p+q+2) := by
  rw [baseZ,Finset.sum_range_succ']
  simp [pairZ,hZ]

lemma zero_wedge (R d : ℤ) (h : 0 < R-d) (p q e : ℕ) :
    wedgeZ 90 R d 0 p q e = atomZ 90 R d (p+q+1) e := by
  rw [wedgeZ,ite_eq_left h]
  induction e generalizing q with
  | zero => rw [triZ, atomZ,sub_zero,base_zero]
  | succ e ih => rw [triZ, atomZ,sub_zero,base_zero,ih,show p+(q+1)+1=p+q+1+1 by omega]

def atom (R d : ℤ) (e r : ℕ) : ℤ :=
  ↑(whole 0 (R-d).toNat d.toNat e r 0)
def tail (R d C : ℤ) (e p r : ℕ) : ℤ :=
  ↑(radPrefix C.toNat (R-d-C).toNat d.toNat p e r)

lemma atom_eq {R d : ℤ} (hd : 0 ≤ d) (h : 0 ≤ R-d) (e q : ℕ) :
    atom R d e (q+1) = atomZ 90 R d q e := by
  have hh : R - (d.toNat:ℤ) = (R-d).toNat := by rw [Int.toNat_of_nonneg hd, Int.toNat_of_nonneg h]
  rw [atom,whole_atom _ _ _ _ R hh,Int.toNat_of_nonneg hd]

lemma tail_eq {R d C : ℤ} (hd : 0 ≤ d) (hd' : d ≤ 1325) (hR : R ≤ 1325)
    (hc : 0 ≤ C) (h : C < R-d) (e p q : ℕ) (he : e ≤ 45) (hr : p+q+2+e ≤ 90) :
    tail R d C e p (p+q+2) = wedgeZ 90 R d C p q e := by
  have hh : R - (d.toNat:ℤ) - (C.toNat:ℤ) = (R-d-C).toNat := by
    rw [Int.toNat_of_nonneg hd,Int.toNat_of_nonneg hc,Int.toNat_of_nonneg (by omega)]
  rw [tail,prefix_eq _ _ _ _ _ _ (by omega) hr he (by omega) (by omega),
    sumPart_cast _ _ _ _ _ _ R hh, Int.toNat_of_nonneg hd, Int.toNat_of_nonneg hc,
    wedgeZ,ite_eq_left h]

lemma none_eq {R d : ℤ} (hd : 0 ≤ d) (h : 0 < R-d) (e i j : ℕ) :
    C3.rad 44 0 R d 0 e 0 (i+j) = atom R d e (44+(i+j)) := by
  rw [C3.rad,ite_eq_left (by decide : 0 < 44),ite_eq_left rfl,
    ite_eq_left (le_min (le_refl 0) h.le)]
  exact (by
    have eq := atom_eq hd h.le e (44+(i+j)-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 44+(i+j))] at eq
    exact eq.symm)

lemma rad_eq {a : ℕ} (ha : 0 < a) (ha' : a < 44) {R d C : ℤ}
    (hd : 0 ≤ d) (hd' : d ≤ 1325) (hR : R ≤ 1325)
    (hc : 0 ≤ C) (h : C < R-d) (e i j : ℕ) (ht : e+i+j ≤ 45) :
    C3.rad 44 a R d C e i j =
      atom R d e (44+(i+j)) - tail R d C e (a+i-1) (44+(i+j)) := by
  have h0 := hc.trans_lt h
  rw [C3.rad,ite_eq_left ha',ite_eq_right ha.ne',max_eq_right hc,zero_wedge _ _ h0]
  have he : 44+(i+j) = (a+i-1)+(44-a+j-1)+2 := by omega
  rw [he,tail_eq hd hd' hR hc h e _ _ (by omega) (by omega)]
  exact congrArg (· - wedgeZ 90 R d C (a+i-1) (44-a+j-1) e)
    (atom_eq hd h0.le e ((a+i-1)+(44-a+j-1)+1)).symm


end Bgp212.P3
end

section
noncomputable section
namespace Bgp212.UV

def diag (a : Bag) := ((splits a.toList).map key).toFinset

lemma mem_diag {a : Bag} {p : Pair} : p ∈ diag a ↔ p.1 + p.2 = a := by
  rw [diag,List.mem_toFinset,splits_spec,Multiset.coe_toList]

lemma diag_list (a : List ℕ) : diag (a : Bag) = ((splits a).map key).toFinset := by
  ext p
  rw [mem_diag,List.mem_toFinset,splits_spec]

def rem (e : ℕ) (p : Pair) : Pair := (p.1.erase e,p.2)
def put (e : ℕ) (p : Pair) : Pair := (e ::ₘ p.1,p.2)

lemma put_rem {e : ℕ} {p : Pair} (h : e ∈ p.1) : put e (rem e p) = p :=
  Prod.ext (Multiset.cons_erase h) rfl

lemma rem_put (e : ℕ) (p : Pair) : rem e (put e p) = p :=
  Prod.ext (Multiset.erase_cons_head ..) rfl

lemma regroup (a : Bag) (g : ℕ → Pair → ℤ) :
    (∑ p ∈ diag a, ∑ e ∈ p.1.toFinset, g e (rem e p)) =
      ∑ e ∈ a.toFinset, ∑ q ∈ diag (a.erase e), g e q := by
  have within (p : Pair) (hp : p ∈ diag a) :
      (∑ e ∈ p.1.toFinset, g e (rem e p)) =
      ∑ e ∈ a.toFinset, if e ∈ p.1 then g e (rem e p) else 0 := by
    have hs : a.toFinset.filter (· ∈ p.1) = p.1.toFinset := by
      ext e
      rw [← mem_diag.mp hp]
      simp only [Finset.mem_filter,Multiset.mem_toFinset,Multiset.mem_add]
      tauto
    rw [← Finset.sum_filter,hs]
  rw [Finset.sum_congr rfl within,Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have ha := Multiset.mem_toFinset.mp he
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (rem e) (put e) ?_ ?_
    (fun p hp => put_rem (Finset.mem_filter.mp hp).2) (fun q _ => rem_put _ _) (fun p _ => rfl)
  · intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    rw [mem_diag]
    change p.1.erase e + p.2 = a.erase e
    apply (Multiset.cons_inj_right e).mp
    rw [← Multiset.cons_add,Multiset.cons_erase he,mem_diag.mp hp,Multiset.cons_erase ha]
  · intro q hq
    refine Finset.mem_filter.mpr ⟨mem_diag.mpr ?_, by simp [put]⟩
    change (e ::ₘ q.1) + q.2 = a
    rw [Multiset.cons_add,mem_diag.mp hq,Multiset.cons_erase ha]

lemma support_list (a : Bag) : a.toList.toFinset = a.toFinset := by
  ext e
  simp

lemma support_coe (a : List ℕ) : (a : Bag).toFinset = a.toFinset := by
  ext e
  simp


end Bgp212.UV
end
end

section
noncomputable section
namespace Bgp212.UV
open B2 (Series conv evalZ massP atDigit sum_pairs)
abbrev Slice := ℕ → ℕ → ℤ

/-- e is the slack exponent, i the shifted power. -/
def index (d e i : ℕ) := (d+1)*e+i
def stretch (d : ℕ) (p : Series) : Series :=
  p.map fun a => ((d+1)*a.1,a.2)
def slab (d : ℕ) (K : Slice) : Series :=
  (List.range (d+1)).flatMap fun e =>
    (List.range (d+1-e)).map fun i => (topDigit d - index d e i, K e i)
def blend (d : ℕ) (a : List ℕ) (p : Series) := conv (stretch d p) (packet a)
def trace (d : ℕ) (K : Slice) (p : Series) : ℤ :=
  atDigit (topDigit d) (conv p (slab d K))

lemma index_bound {d e i : ℕ} (h : e+i ≤ d) : index d e i ≤ topDigit d := by
  unfold index topDigit
  nlinarith
lemma index_unique {d e i f j : ℕ} (h₁ : e+i ≤ d) (h₂ : f+j ≤ d)
    (he : index d e i = index d f j) : e = f ∧ i = j := by
  unfold index at he
  rcases lt_trichotomy e f with hl|hl|hl
  · have h := Nat.mul_le_mul_left (d+1) (show e+1 ≤ f by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  · subst f; omega
  · have h := Nat.mul_le_mul_left (d+1) (show f+1 ≤ e by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega

def lookup (N m : ℕ) (p : Series) : ℤ :=
  (p.map fun v => if m+v.1=N then v.2 else 0).sum
lemma lookup_slab (d : ℕ) (K : Slice) (e i : ℕ) (h : e+i ≤ d) :
    lookup (topDigit d) (index d e i) (slab d K) = K e i := by
  rw [lookup,slab,sum_pairs,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))]
  · simp only [List.map_map,Function.comp_def,← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · exact ite_eq_left (Nat.add_sub_of_le (index_bound h))
    · intro j hj hn
      have hj' := Finset.mem_range.mp hj
      apply ite_eq_right
      intro hu
      have h2 : e+j ≤ d := by omega
      have hb := index_bound h2
      exact hn (index_unique h2 h (by omega)).2
  · intro f hf hn
    have hf' := Finset.mem_range.mp hf
    simp only [List.map_map,Function.comp_def,← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    apply ite_eq_right
    intro hu
    have h2 : f+j ≤ d := by omega
    have hb := index_bound h2
    exact hn (index_unique h2 h (by omega)).1

lemma atDigit_conv (m : ℕ) (p q : Series) :
    atDigit m (conv p q) = (p.map (fun x => x.2 * lookup m x.1 q)).sum := by
  rw [atDigit,conv,sum_pairs]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x _
  rw [List.map_map,lookup,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y _
  simp only [Function.comp_apply]
  split <;> simp

lemma blend_spec (d : ℕ) (K : Slice) (a : List ℕ) (p : Series)
    (hp : ∀ z ∈ p, z.1+deg a ≤ d) :
    trace d K (blend d a p) = (p.map (fun z => z.2 * applyT a (K z.1) 0)).sum := by
  rw [trace,atDigit_conv,blend,conv,sum_pairs,stretch,List.map_map]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro z hz
  simp only [Function.comp_apply,List.map_map,applyT_packet,polyAt,zero_add]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y hy
  simp only [Function.comp_apply]
  have h := packet_bound hy
  have hh := hp z hz
  change z.2 * y.2 * lookup (topDigit d) (index d z.1 y.1) (slab d K) = _
  rw [lookup_slab _ _ _ _ (by omega),mul_assoc]

def blockAt (b d : ℕ) (p : Series) : ℤ :=
  (p.map fun z => z.2 * (↑((b^(d+1))^z.1 : ℕ) : ℤ)).sum
lemma eval_stretch (b d : ℕ) (p : Series) : evalZ b (stretch d p) = blockAt b d p := by
  simp only [evalZ,stretch,List.map_map,Function.comp_def,blockAt,Nat.cast_pow,pow_mul]
lemma mass_stretch (d : ℕ) (p : Series) : massP (stretch d p) = massP p := by
  simp only [massP,stretch,List.map_map,Function.comp_def]
lemma eval_blend (b d : ℕ) (a : List ℕ) (p : Series) :
    evalZ b (blend d a p) = blockAt b d p * (fastPowers b a : ℤ) := by
  rw [blend,B2.eval_conv,eval_packet,powers_fast,eval_stretch]
lemma mass_blend (d : ℕ) (a : List ℕ) (p : Series) :
    massP (blend d a p) = massP p * fastPowers 1 a := by
  rw [blend,B2.mass_conv,mass_packet,powers_fast,mass_stretch]

lemma extract_spec (b d : ℕ) (K : Slice) (p : Series)
    (hb : 2 * (massP p * massP (slab d K)) < b) :
    extract b d (evalZ b p * evalZ b (slab d K)) = trace d K p := by
  rw [trace,extract,← B2.eval_conv,Nat.cast_pow]
  have hh : 0 < topDigit d := by unfold topDigit; positivity
  generalize topDigit d = v at *
  cases v with
  | zero => omega
  | succ m => exact B2.read_signed m _ (by rw [B2.mass_conv]; exact hb)


end Bgp212.UV
end
end

section
namespace Bgp212.C3
open SquareH
private theorem ok0 : validRows chunk0 := by unfold validRows; decide +kernel
private theorem ok1 : validRows chunk1 := by unfold validRows; decide +kernel
private theorem ok2 : validRows chunk2 := by unfold validRows; decide +kernel
private theorem ok3 : validRows chunk3 := by unfold validRows; decide +kernel
private theorem ok4 : validRows chunk4 := by unfold validRows; decide +kernel
private theorem ok5 : validRows chunk5 := by unfold validRows; decide +kernel
private theorem ok6 : validRows chunk6 := by unfold validRows; decide +kernel
private theorem ok7 : validRows chunk7 := by unfold validRows; decide +kernel
private theorem ok8 : validRows chunk8 := by unfold validRows; decide +kernel
private theorem ok9 : validRows chunk9 := by unfold validRows; decide +kernel
private theorem ok10 : validRows chunk10 := by unfold validRows; decide +kernel
private theorem ok11 : validRows chunk11 := by unfold validRows; decide +kernel
private theorem ok12 : validRows chunk12 := by unfold validRows; decide +kernel
private theorem ok13 : validRows chunk13 := by unfold validRows; decide +kernel
private theorem ok14 : validRows chunk14 := by unfold validRows; decide +kernel
private theorem ok15 : validRows chunk15 := by unfold validRows; decide +kernel
private theorem ok16 : validRows chunk16 := by unfold validRows; decide +kernel
private theorem ok17 : validRows chunk17 := by unfold validRows; decide +kernel
private theorem ok18 : validRows chunk18 := by unfold validRows; decide +kernel
private theorem ok19 : validRows chunk19 := by unfold validRows; decide +kernel
private theorem ok20 : validRows chunk20 := by unfold validRows; decide +kernel
private theorem ok21 : validRows chunk21 := by unfold validRows; decide +kernel
private theorem ok22 : validRows chunk22 := by unfold validRows; decide +kernel
private theorem ok23 : validRows chunk23 := by unfold validRows; decide +kernel
private theorem ok24 : validRows chunk24 := by unfold validRows; decide +kernel
private theorem ok25 : validRows chunk25 := by unfold validRows; decide +kernel
private theorem ok26 : validRows chunk26 := by unfold validRows; decide +kernel
private theorem ok27 : validRows chunk27 := by unfold validRows; decide +kernel
theorem valid_squareRows : validRows rows := by
  intro r hr
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hr
  have h : ∀ q ∈ [chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15,chunk16,chunk17,chunk18,chunk19,chunk20,chunk21,chunk22,chunk23,chunk24,chunk25,chunk26,chunk27], validRows q := by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    exact ⟨ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,ok24,ok25,ok26,ok27⟩
  exact h l hl r hm
end Bgp212.C3
end

section
namespace Bgp212.P3
open Bgp212.Moments (HZ)

def room (a b : ℕ) : ℤ := 1325 - ((a:ℤ)+b)*82

/-- A row of the compact kernel has fixed a, b, e and r=44+i+j.
All entries access the same four polynomials at the packing radix. -/
def row (a b e r i j : ℕ) : ℤ :=
  let R := room a b
  if a < 8 then
    let A := HZ a
    let L := HZ (a+1)
    let B := R-82-L
    let P := a+i
    let Q := 44-a+j
    let x := P-1
    let y := Q-1
    5000 * tail R 80 A e x r + ((a:ℤ)+1) *
      (B * (atom R 82 e r - tail R 82 B e y r)
       - (Q:ℤ) * (atom R 82 e (r+1) - tail R 82 B e Q (r+1))
       - (R-82) * tail R 82 A e x r
       + (P:ℤ) * (tail R 82 A e P (r+1) - tail R 82 L e P (r+1))
       + (Q:ℤ) * tail R 82 A e x (r+1)
       + L * tail R 82 L e x r)
  else 5000 * atom R 80 e r

def atDegree (a b e t i : ℕ) : ℤ := row a b e (44+t) i (t-i)

def evalLower (a b e i j : ℕ) : ℤ := row a b e (44+(i+j)) i j

lemma ranges (a b : ℕ) (ha : 1 ≤ a) (ha' : a < 8) (hb : b ≤ 2) :
    0 ≤ HZ a ∧ HZ a < room a b - 82 ∧
    0 ≤ HZ (a+1) ∧ HZ (a+1) < room a b - 82 ∧ 0 < HZ (a+1) := by
  have h : ∀ x : Fin 8, ∀ y : Fin 3, 1 ≤ x.val →
      0 ≤ HZ x.val ∧ HZ x.val < room x.val y.val - 82 ∧
      0 ≤ HZ (x.val+1) ∧ HZ (x.val+1) < room x.val y.val - 82 ∧
      0 < HZ (x.val+1) := by decide +kernel
  exact h ⟨a,ha'⟩ ⟨b,by omega⟩ ha

theorem evalLower_spec (a b e i j : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 8) (hb : b ≤ 2)
    (h : e+i+j ≤ 44) : evalLower a b e i j = C3.lowerKernel a b e i j := by
  have hR : room a b ≤ 1325 := by unfold room; omega
  have hR' : 0 < room a b - 82 := by unfold room; omega
  have h80 := none_eq (R:=room a b) (d:=80) (by decide) (by omega) e i j
  unfold C3.lowerKernel
  change evalLower a b e i j =
    if a < 8 then C3.affineKernel 44 a .none (room a b) 80 0 .none 5000 e i j -
      C3.affineKernel 44 a .left (room a b) 80 (HZ a) .none 5000 e i j +
      ((a:ℤ)+1)*(C3.affineKernel 44 a .left (room a b) 82 (HZ a) .all (room a b-82) e i j -
        C3.affineKernel 44 a .left (room a b) 82 (HZ (a+1)) .left (HZ (a+1)) e i j +
        C3.affineKernel 44 a .right (room a b) 82 (room a b-82-HZ (a+1)) .right
          (room a b-82-HZ (a+1)) e i j -
        C3.affineKernel 44 a .none (room a b) 82 0 .right (room a b-82-HZ (a+1)) e i j)
    else C3.affineKernel 44 a .none (room a b) 80 0 .none 5000 e i j
  by_cases hs : a < 8
  · obtain ⟨hc,hc',hl,hl',hlp⟩ := ranges a b ha hs hb
    have hh := none_eq (R:=room a b) (d:=82) (by decide) hR' e
    have hf := rad_eq (a:=a) (by omega) (by omega) (R:=room a b) (d:=80) (by decide)
      (by decide) hR hc (by omega) e i j (by omega)
    have hx := rad_eq (a:=a) (by omega) (by omega) (R:=room a b) (d:=82) (by decide)
      (by decide) hR hc hc' e
    have hy := rad_eq (a:=a) (by omega) (by omega) (R:=room a b) (d:=82) (by decide)
      (by decide) hR hl hl' e
    have hz := rad_eq (a:=44-a) (by omega) (by omega) (R:=room a b) (d:=82)
      (C:=room a b-82-HZ (a+1)) (by decide) (by decide) hR (by omega) (by omega) e
    simp only [evalLower,row,hs,ite_true,C3.affineKernel,C3.increment,C3.incA,C3.incB,C3.orient]
    rw [h80,hf,hx i j (by omega),hx (i+1) j (by omega),hx i (j+1) (by omega),
      hy i j (by omega),hy (i+1) j (by omega),hz j i (by omega),hz (j+1) i (by omega),
      hh i j, hh i (j+1)]
    rw [show j+i=i+j by omega,show i+1+j=i+j+1 by omega,show j+1+i=i+j+1 by omega,
      show i+(j+1)=i+j+1 by omega,show 44+(i+j+1)=44+(i+j)+1 by omega,
      show a+(i+1)-1=a+i by omega,show 44-a+(j+1)-1=44-a+j by omega]
    ring
  · simp only [evalLower,row,hs,ite_false,C3.affineKernel,C3.increment,C3.orient,h80,sub_zero]


end Bgp212.P3
end

section
noncomputable section
namespace Bgp212.UV

private def slice (m : ℕ) (F : A3.Weight) (u : ℕ) (p : Pair) : ℤ :=
  ((nmon p.2.toList m * B2.shapeFac p.2.toList : ℕ) : ℤ) *
    applyT p.1.toList (fun k => F k (deg p.2.toList)) u

def part (s m : ℕ) (F : A3.Weight) (u : ℕ) (p : Pair) : ℤ :=
  (nmon p.1.toList s : ℤ) * slice m F u p

private lemma to_list_perm (a : List ℕ) : (a : Bag).toList.Perm a :=
  Multiset.coe_eq_coe.mp (Multiset.coe_toList _)

lemma part_key (s m : ℕ) (F : A3.Weight) (u : ℕ) (p : List ℕ × List ℕ) :
    part s m F u (key p) =
      ((nmon p.1 s * nmon p.2 m * B2.shapeFac p.2 : ℕ) : ℤ) *
        applyT p.1 (fun k => F k (deg p.2)) u := by
  have h₁ := to_list_perm p.1
  have h₂ := to_list_perm p.2
  have hd : deg (p.2 : Bag).toList = deg p.2 := (h₂.map Nat.succ).sum_eq
  have hf : B2.shapeFac (p.2 : Bag).toList = B2.shapeFac p.2 :=
    (h₂.map fun e : ℕ => Nat.factorial (e+1)).prod_eq
  simp only [part,key,slice,nmon_perm h₁,nmon_perm h₂,hf,hd,applyT_perm h₁,Nat.cast_mul,mul_assoc]

private lemma slice_put (m : ℕ) (F : A3.Weight) (u e : ℕ) (p : Pair) :
    slice m F u (put e p) =
      ∑ i ∈ Finset.range (e+2), C3.stepWeight 82 (e+1) i * slice m F (u+i) p := by
  have h : (e ::ₘ p.1).toList.Perm (e :: p.1.toList) := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,← Multiset.cons_coe,Multiset.coe_toList]
  simp only [slice,put,applyT_perm h,applyT,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma part_next (s m : ℕ) (F : A3.Weight) (u : ℕ) (p : Pair) :
    part (s+1) m F u p = part s m F u p +
      ∑ e ∈ p.1.toFinset, ∑ i ∈ Finset.range (e+2),
        C3.stepWeight 82 (e+1) i * part s m F (u+i) (rem e p) := by
  rw [part,nmon_next,add_mul,Finset.sum_mul,support_list]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl ?_)
  intro e he
  have h : (p.1.toList.erase e).Perm (rem e p).1.toList := by
    rw [← Multiset.coe_eq_coe,← Multiset.coe_erase,Multiset.coe_toList,Multiset.coe_toList]
    rfl
  have hq : slice m F u p = slice m F u (put e (rem e p)) :=
    by rw [put_rem (Multiset.mem_toFinset.mp he)]
  rw [nmon_perm h,hq,slice_put,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma diag_zero (m : ℕ) (a : List ℕ) (F : A3.Weight) (u : ℕ) :
    (∑ p ∈ diag (a : Bag), part 0 m F u p) =
    ((nmon a m * B2.shapeFac a : ℕ) : ℤ) * F u (deg a) := by
  rw [Finset.sum_eq_single_of_mem (key ([],a)) (by simp [mem_diag,key]),part_key]
  · simp [nmon, repeats, applyT]
  · intro p hp hne
    have hn : p.1.toList ≠ [] := by
      intro h
      have he := congrArg (fun l : List ℕ => (l : Bag)) h
      rw [Multiset.coe_toList] at he
      have ha := mem_diag.mp hp
      rw [he] at ha
      simp only [Multiset.coe_nil,zero_add] at ha
      exact hne (Prod.ext he ha)
    have hl : ¬ p.1.toList.length ≤ 0 := by simpa using hn
    rw [part,nmon,ite_eq_right hl,Nat.cast_zero,zero_mul]

theorem eval_diag (s m : ℕ) (a : List ℕ) (F : A3.Weight) (u : ℕ) :
    A3.eval s 0 m a F u 0 = ∑ p ∈ diag (a : Bag), part s m F u p := by
  induction s generalizing a u with
  | zero => rw [A3.eval_zero,diag_zero,Nat.zero_add]
  | succ s ih =>
    rw [A3.eval_succ_left]
    simp_rw [ih,part_next,Finset.sum_add_distrib]
    congr 1
    let g (e : ℕ) (p : Pair) :=
      ∑ i ∈ Finset.range (e+2), C3.stepWeight 82 (e+1) i * part s m F (u+i) p
    rw [regroup (a : Bag) g,support_coe]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [g,Multiset.coe_erase,Finset.mul_sum]
    rw [Finset.sum_comm]


end Bgp212.UV
end
end

section
namespace Bgp212.P3

def fastLower (a b e i j : ℕ) : ℤ := evalLower a b e i j
def K (b e i j : ℕ) : ℤ := fastLower 1 b e i j

theorem fastLower_spec (a b e i j : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 8) (hb : b ≤ 2)
    (h : e+i+j ≤ 44) : fastLower a b e i j = Bgp212.C3.lowerKernel a b e i j :=
  evalLower_spec a b e i j ha ha' hb h

theorem K_spec (b e i j : ℕ) (hb : b = 1 ∨ b = 2) (h : e+i+j ≤ 44) :
    K b e i j = Bgp212.C3.lowerKernel 1 b e i j :=
  fastLower_spec 1 b e i j (by decide) (by decide) (by omega) h

theorem atDegree_spec (a b e t i : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 8) (hb : b ≤ 2)
    (ht : e+t ≤ 44) (hi : i ≤ t) :
    atDegree a b e t i = C3.lowerKernel a b e i (t-i) := by
  rw [← evalLower_spec _ _ _ _ _ ha ha' hb (by omega),evalLower,Nat.add_sub_of_le hi]
  rfl



end Bgp212.P3
end

section
noncomputable section
namespace Bgp212.UV

lemma uv_deg {a : List ℕ} : B2.deg a = Bgp212.deg a :=
  (A3.degree_same a).symm

theorem uv_formula (s m : ℕ) (a : List ℕ) (F : A3.Weight) :
    A3.eval s 0 m a F 0 0 =
      ((splits a).map (fun p =>
        ((nmon p.1 s * nmon p.2 m * B2.shapeFac p.2 : ℕ) : ℤ) *
          applyT p.1 (fun u => F u (deg p.2)) 0)).sum := by
  rw [eval_diag,diag_list,List.sum_toFinset _ (splits_nodup a),List.map_map]
  simp only [Function.comp_def,part_key]

private lemma weighted_transpose {α β : Type} (l : List α) (r : List β)
    (f : α → ℤ) (g : β → ℤ) (h : α → β → ℤ) :
    (l.map fun a => f a * (r.map (fun b => g b * h a b)).sum).sum =
    (r.map fun b => g b * (l.map (fun a => f a * h a b)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,List.sum_map_add]
    rw [ih,← List.sum_map_mul_left]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun _ _ => mul_left_comm ..)

theorem uv_rows (s : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (rs : List B2.Row) :
    Bgp212Simplex.rowsZ (fun a e => A3.eval s 0 (44-s) a (F e) 0 0) rs =
      (rs.map fun r => ((splits r.1).map fun p =>
        ((nmon p.1 s * nmon p.2 (44-s) * B2.shapeFac p.2 : ℕ) : ℤ) *
          (r.2.map fun z => z.2 * applyT p.1 (fun u => F z.1 u (deg p.2)) 0).sum).sum).sum := by
  unfold Bgp212Simplex.rowsZ Bgp212Simplex.seriesZ
  apply congrArg List.sum
  refine List.map_congr_left fun r _ => ?_
  simp only [uv_formula]
  exact weighted_transpose r.2 (splits r.1) Prod.snd
    (fun p => ((nmon p.1 s * nmon p.2 (44-s) * B2.shapeFac p.2 : ℕ) : ℤ))
    (fun z p => applyT p.1 (fun u => F z.1 u (deg p.2)) 0)




end Bgp212.UV
end
end

section
namespace Bgp212.P3

def dot (b r e j : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => dot b r e j i + A3.transWeight r i * atDegree 1 b e (i+j) i

def firstSlice (b r e j : ℕ) : ℤ := dot b r e j (r+1)

lemma dot_spec (b r e j u : ℕ) (hb : b = 1 ∨ b = 2) (h : e+j+r ≤ 44) (hu : u ≤ r+1) :
    dot b r e j u = ∑ i ∈ Finset.range u, C3.stepWeight 82 r i * C3.lowerKernel 1 b e i j := by
  induction u with
  | zero => simp [dot]
  | succ i ih =>
    rw [dot, Finset.sum_range_succ, ih (by omega), A3.transWeight_spec,
      atDegree_spec _ _ _ _ _ (by decide) (by decide) (by omega) (by omega) (by omega),
      Nat.add_sub_cancel_left]

theorem firstSlice_spec (b r e j : ℕ) (hb : b = 1 ∨ b = 2) (h : e+j+r ≤ 44) :
    firstSlice b r e j =
      ∑ i ∈ Finset.range (r+1), C3.stepWeight 82 r i * C3.lowerKernel 1 b e i j :=
  dot_spec b r e j (r+1) hb h le_rfl


end Bgp212.P3
end

section
/-! Reduce the radial slack exponent to the level zero table. -/
noncomputable section
namespace Bgp212.P3
open Bgp212.Moments (HZ)

def weight (d : ℤ) (e k : ℕ) : ℤ := (e.descFactorial k : ℤ) * d^(e-k)
lemma weight_div (d : ℤ) {e k : ℕ} (hk : k ≤ e) :
    weight d e k = ((e.factorial / (e-k).factorial : ℕ) : ℤ) * d^(e-k) := by
  rw [weight,Nat.descFactorial_eq_div hk]

lemma expand (d : ℤ) (T : ℕ → ℕ → ℤ)
    (hs : ∀ q e, T q (e+1) = d^(e+1)*T q 0 + ((e:ℤ)+1)*T (q+1) e)
    (q e : ℕ) :
    T q e = ∑ k ∈ Finset.range (e+1), weight d e k * T (q+k) 0 := by
  induction e generalizing q with
  | zero => simp [weight]
  | succ e ih =>
    rw [hs, Finset.sum_range_succ',ih (q+1), Finset.mul_sum,add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [weight, weight, Nat.succ_descFactorial_succ,Nat.succ_sub_succ_eq_sub,
        Int.natCast_mul,Int.natCast_add,Int.natCast_one,show q+1+k=q+(k+1) by omega]
      ring
    · simp [weight]

theorem triZ_expand (N : ℕ) (R d a : ℤ) (p q e : ℕ) :
    Moments.triZ N R d a p q e =
      ∑ k ∈ Finset.range (e+1), weight d e k * Moments.triZ N R d a p (q+k) 0 :=
  expand d (Moments.triZ N R d a p) (fun q e => by rw [Moments.triZ,Moments.triZ]) q e

theorem atomZ_expand (N : ℕ) (R d : ℤ) (q e : ℕ) :
    Moments.atomZ N R d q e =
      ∑ k ∈ Finset.range (e+1), weight d e k * Moments.atomZ N R d (q+k) 0 :=
  expand d (Moments.atomZ N R d) (fun q e => by rw [Moments.atomZ,Moments.atomZ]) q e

theorem wedgeZ_expand (N : ℕ) (R d a : ℤ) (p q e : ℕ) :
    Moments.wedgeZ N R d a p q e =
      ∑ k ∈ Finset.range (e+1), weight d e k * Moments.wedgeZ N R d a p (q+k) 0 := by
  by_cases h : a < R-d
  · simp only [Moments.wedgeZ,h,ite_true]
    exact triZ_expand N R d a p q e
  · simp [Moments.wedgeZ,h]

theorem rad_expand {n a : ℕ} (ha : a < n) (R d C : ℤ) (e i j : ℕ) :
    C3.rad n a R d C e i j =
      ∑ k ∈ Finset.range (e+1), weight d e k * C3.rad n a R d C 0 i (j+k) := by
  by_cases h : a = 0
  · subst a
    by_cases hc : 0 ≤ min C (R-d)
    · simp only [C3.rad,ha,ite_true,hc]
      rw [atomZ_expand]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show n+j-1+k=n+(j+k)-1 by omega]
    · simp only [C3.rad,ha,hc,ite_true,ite_false,mul_zero,Finset.sum_const_zero]
  · simp only [C3.rad,ha,ite_true,h,ite_false,mul_sub,Finset.sum_sub_distrib]
    rw [wedgeZ_expand,wedgeZ_expand 90 R d (max 0 C) _ _ e]
    apply congrArg₂ (· - ·) <;> refine Finset.sum_congr rfl fun k _ => ?_ <;>
      rw [show n-a+j-1+k=n-a+(j+k)-1 by omega]

def oriented (a b : ℕ) (u : C3.Side) (d C : ℤ) (e i j : ℕ) : ℤ :=
  C3.orient 44 a u (room a b) d C e i j

lemma orient_left {a : ℕ} (ha : a < 44) (b : ℕ) (u : C3.Side) (hu : u = .left ∨ u = .none)
    (d C : ℤ) (e i j : ℕ) :
    oriented a b u d C e i j = ∑ k ∈ Finset.range (e+1),
      weight d e k * oriented a b u d C 0 i (j+k) := by
  rcases hu with rfl | rfl
  · exact rad_expand ha _ _ _ _ _ _
  · simp only [oriented,C3.orient,← Nat.add_assoc]
    exact rad_expand (show 0 < 44 by decide) _ _ _ e 0 (i+j)

lemma orient_right {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (d C : ℤ) (e i j : ℕ) :
    oriented a b .right d C e i j = ∑ k ∈ Finset.range (e+1),
      weight d e k * oriented a b .right d C 0 (i+k) j :=
  rad_expand (show 44-a < 44 by omega) _ _ _ e j i

/-- Four functions of the two radial degrees at e=0. -/
def part80 (a b i j : ℕ) : ℤ :=
  5000 * (oriented a b .none 80 0 0 i j -
    if a < 8 then oriented a b .left 80 (HZ a) 0 i j else 0)

def partLeft (a b i j : ℕ) : ℤ :=
  let f := oriented a b .left 82 (HZ a) 0
  let g := oriented a b .left 82 (HZ (a+1)) 0
  (room a b-82)*f i j - ((a+i:ℕ):ℤ)*f (i+1) j - ((44-a+j:ℕ):ℤ)*f i (j+1) -
    HZ (a+1)*g i j + ((a+i:ℕ):ℤ)*g (i+1) j

def partCorrection (a b i j : ℕ) : ℤ := oriented a b .left 82 (HZ a) 0 i (j+1)

def partRight (a b i j : ℕ) : ℤ :=
  let B := room a b-82-HZ (a+1)
  let f := oriented a b .right 82 B 0
  let g := oriented a b .none 82 0 0
  B*(f i j-g i j) - ((44-a+j:ℕ):ℤ)*(f i (j+1)-g i (j+1))

def price0 (a b e i j k : ℕ) : ℤ :=
  weight 80 e k * part80 a b i (j+k) +
    if a < 8 then
      ((a:ℤ)+1) * (weight 82 e k * (partLeft a b i (j+k) +
        (k:ℤ) * partCorrection a b i (j+k) + partRight a b (i+k) j))
    else 0

lemma orient_none_i (a b : ℕ) (d : ℤ) (e i j : ℕ) :
    oriented a b .none d 0 e i j = ∑ k ∈ Finset.range (e+1),
      weight d e k * oriented a b .none d 0 0 (i+k) j := by
  simp only [oriented,C3.orient]
  rw [rad_expand (n:=44) (a:=0) (by decide)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show i+j+k=i+k+j by omega]


/-- Complete signed lowering. The shift k affects Q=44-a+j in the
all-coordinate affine weight. The correction restores its original value. -/
theorem lower_expand (a b e i j : ℕ) (ha : 1 ≤ a) (ha' : a < 44) :
    C3.lowerKernel a b e i j = ∑ k ∈ Finset.range (e+1), price0 a b e i j k := by
  have hleft (d C : ℤ) (u v : ℕ) := orient_left ha' b .left (Or.inl rfl) d C e u v
  have hright (C : ℤ) (u v : ℕ) := orient_right ha b 82 C e u v
  have hfull := orient_left ha' b .none (Or.inr rfl) 80 0 e i j
  have hnone (u v : ℕ) := orient_none_i a b 82 e u v
  have ho (u : C3.Side) (d C : ℤ) (r x y : ℕ) : C3.orient 44 a u (room a b) d C r x y = oriented a b u d C r x y := rfl
  unfold C3.lowerKernel
  rw [← room]
  by_cases hs : a < 8
  · simp only [hs,ite_true,C3.affineKernel,C3.increment,C3.incA,C3.incB,ho,
      hfull,hleft,hright,hnone,Finset.mul_sum,sub_zero,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [price0,part80,partLeft,partRight,partCorrection,hs,ite_true,
      show j+1+k=j+k+1 by omega,show 44-a+(j+k)=44-a+j+k by omega,Int.natCast_add]
    ring
  · simp only [hs,ite_false,C3.affineKernel,C3.increment,ho,
      hfull,Finset.mul_sum,sub_zero,price0,part80,add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring




end Bgp212.P3
end
end

section
namespace Bgp212.P3

/-- Packed by unshifted degree j=2*k, then by e. One row contains all i. -/
abbrev Slab := List (List ℕ)

def takeEntry (T : Slab) (k e i : ℕ) : ℤ :=
  Int.ofNat ((((T.getD k []).getD e 0) >>> (1120*i)) % (2^1120))

def below (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => (p n && below p n)

theorem below_ok {p : ℕ → Bool} {n : ℕ} (h : below p n = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact ih h.2 hl
    · exact h.1

def checkSlice (T : Slab) (a t : ℕ) : Bool :=
  below (fun e => below (fun k =>
    takeEntry T k e (t-2*k) == atDegree a 0 e t (t-2*k)) (min 21 (t/2+1))) (45-t)

theorem slab_spec {T : Slab} {a : ℕ} (hv : ∀ t < 45, checkSlice T a t = true)
    (ha : 1 ≤ a) (ha' : a ≤ 8) (k e i : ℕ) (hk : k ≤ 20) (h : e+i ≤ 44-2*k) :
    takeEntry T k e i = C3.lowerKernel a 0 e i (2*k) := by
  have hp := hv (i+2*k) (by omega)
  unfold checkSlice at hp
  have he := below_ok hp (show e < 45-(i+2*k) by omega)
  have hw := eq_of_beq (below_ok he (show k < min 21 ((i+2*k)/2+1) by omega))
  rw [Nat.add_sub_cancel, atDegree_spec _ _ _ _ _ ha ha' (by decide) (by omega) (by omega),
    Nat.add_sub_cancel_left] at hw
  exact hw

end Bgp212.P3
end

section
namespace Bgp212.UV

def keep (k : ℕ) (a : List ℕ) := (splits a).filter (fun q =>
  decide (q.1.length ≤ 8 ∧ deg q.2 = k))

noncomputable def uv_component (s k : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (rs : List B2.Row) :=
  (rs.map fun r => ((keep k r.1).map fun p =>
    ((nmon p.1 s * nmon p.2 (44-s) * B2.shapeFac p.2 : ℕ) : ℤ) *
      (r.2.map fun z => z.2 * applyT p.1 (fun u => F z.1 u k) 0).sum).sum).sum

end Bgp212.UV
end

section
namespace Bgp212.P3
open Bgp212.Moments (HZ)

def zero80 (a b i j : ℕ) : ℤ :=
  let R := room a b
  if a < 8 then 5000 * tail R 80 (HZ a) 0 (a+i-1) (44+(i+j))
  else 5000 * atom R 80 0 (44+(i+j))

def leftZero (a b : ℕ) (C : ℤ) (i j : ℕ) : ℤ :=
  let R := room a b
  atom R 82 0 (44+(i+j)) - tail R 82 C 0 (a+i-1) (44+(i+j))

def zeroLeft (a b i j : ℕ) : ℤ :=
  let f := leftZero a b (HZ a)
  let g := leftZero a b (HZ (a+1))
  (room a b-82)*f i j - ((a+i:ℕ):ℤ)*f (i+1) j - ((44-a+j:ℕ):ℤ)*f i (j+1) -
    HZ (a+1)*g i j + ((a+i:ℕ):ℤ)*g (i+1) j

def zeroCorrection (a b i j : ℕ) : ℤ := leftZero a b (HZ a) i (j+1)

def zeroRight (a b i j : ℕ) : ℤ :=
  let R := room a b
  let B := R-82-HZ (a+1)
  let Q := 44-a+j
  (Q:ℤ) * tail R 82 B 0 Q (44+(i+j)+1) - B * tail R 82 B 0 (Q-1) (44+(i+j))

lemma zero80_spec (a b i j : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 8) (hb : b ≤ 2) (h : i+j ≤ 44) :
    zero80 a b i j = part80 a b i j := by
  have hR : room a b ≤ 1325 := by unfold room; omega
  have hR' : 0 < room a b - 80 := by unfold room; omega
  simp only [zero80,part80,oriented,C3.orient,none_eq (by decide : (0:ℤ) ≤ 80) hR']
  by_cases hs : a < 8
  · obtain ⟨hc,hc',_⟩ := ranges a b ha hs hb
    rw [ite_eq_left hs,ite_eq_left hs,rad_eq ha (by omega) (by decide : (0:ℤ) ≤ 80)
      (by decide) hR hc (by omega) 0 i j (by omega)]
    ring
  · rw [ite_eq_right hs,ite_eq_right hs,sub_zero]

lemma leftZero_spec (a b i j : ℕ) (C : ℤ) (ha : 1 ≤ a) (ha' : a < 8) (h : i+j ≤ 45)
    (hc : 0 ≤ C) (hc' : C < room a b-82) :
    leftZero a b C i j = oriented a b .left 82 C 0 i j := by
  have hR : room a b ≤ 1325 := by unfold room; omega
  exact (rad_eq ha (by omega : a < 44) (by decide : (0:ℤ) ≤ 82) (by decide)
    hR hc hc' 0 i j (by omega)).symm

lemma zeroLeft_spec (a b i j : ℕ) (ha : 1 ≤ a) (ha' : a < 8) (hb : b ≤ 2) (h : i+j ≤ 44) :
    zeroLeft a b i j = partLeft a b i j := by
  obtain ⟨hc,hc',hl,hl',_⟩ := ranges a b ha ha' hb
  have hf (i j : ℕ) (ht : i+j ≤ 45) := leftZero_spec a b i j _ ha ha' ht hc hc'
  have hg (i j : ℕ) (ht : i+j ≤ 45) := leftZero_spec a b i j _ ha ha' ht hl hl'
  unfold zeroLeft partLeft
  dsimp only
  rw [hf i j (by omega),hf (i+1) j (by omega),hf i (j+1) (by omega),
      hg i j (by omega),hg (i+1) j (by omega)]

lemma zeroCorrection_spec (a b i j : ℕ) (ha : 1 ≤ a) (ha' : a < 8) (hb : b ≤ 2) (h : i+j ≤ 44) :
    zeroCorrection a b i j = partCorrection a b i j := by
  obtain ⟨hc,hc',_⟩ := ranges a b ha ha' hb
  exact leftZero_spec a b i (j+1) _ ha ha' (by omega) hc hc'

lemma zeroRight_spec (a b i j : ℕ) (ha : 1 ≤ a) (ha' : a < 8) (hb : b ≤ 2) (h : i+j ≤ 44) :
    zeroRight a b i j = partRight a b i j := by
  have hR : room a b ≤ 1325 := by unfold room; omega
  have hR' : 0 < room a b - 82 := by unfold room; omega
  obtain ⟨_,_,_,hl',hlp⟩ := ranges a b ha ha' hb
  have hh := none_eq (R:=room a b) (d:=82) (by decide) hR' 0
  have hz := rad_eq (a:=44-a) (by omega) (by omega) (R:=room a b) (d:=82)
    (C:=room a b-82-HZ (a+1)) (by decide) (by decide) hR (by omega) (by omega) 0
  simp only [zeroRight,partRight,oriented,C3.orient,hh]
  rw [hz j i (by omega),hz (j+1) i (by omega),
    show j+i=i+j by omega, show j+1+i=i+j+1 by omega, show i+(j+1)=i+j+1 by omega,
    show 44+(i+j+1)=44+(i+j)+1 by omega, show 44-a+(j+1)-1=44-a+j by omega]
  ring

def weightedZero (a b e i j k : ℕ) : ℤ :=
  weight 80 e k * zero80 a b i (j+k) +
    if a < 8 then
      ((a:ℤ)+1) * (weight 82 e k * (zeroLeft a b i (j+k) +
        (k:ℤ) * zeroCorrection a b i (j+k) + zeroRight a b (i+k) j))
    else 0

theorem lower_zero (a b e i j : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 8) (hb : b ≤ 2)
    (h : e+i+j ≤ 44) :
    C3.lowerKernel a b e i j = ∑ k ∈ Finset.range (e+1), weightedZero a b e i j k := by
  rw [lower_expand _ _ _ _ _ ha (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [price0,weightedZero,zero80_spec _ _ _ _ ha ha' hb (by omega)]
  split
  next hs =>
    rw [zeroLeft_spec _ _ _ _ ha hs hb (by omega),zeroCorrection_spec _ _ _ _ ha hs hb (by omega),
      zeroRight_spec _ _ _ _ ha hs hb (by omega)]
  · rfl


end Bgp212.P3
end

section
namespace Bgp212.R4

def shifted (d stride : ℕ) (q : Bool) (r : B2.Series) : B2.Series :=
  r.flatMap fun x => (List.range (x.1+1)).map fun i =>
    (stride*i, x.2 * P3.weight d x.1 i * (if q then (i:ℤ) else 1))

end Bgp212.R4
end

section
namespace Bgp212.UV

def soundRow (r : B2.Row) : Bool :=
  decide (deg r.1 ≤ 40) && r.1.all (fun x => (x+1) % 2 == 0)

lemma soundRows : SquareH.rows.all soundRow = true := by decide +kernel

theorem rows_bounds : ∀ r ∈ SquareH.rows, deg r.1 ≤ 40 ∧ ∀ x ∈ r.1, Even (x+1) := by
  intro r hr
  have h := List.all_eq_true.mp soundRows r hr
  simpa [soundRow,Nat.even_iff] using h


end Bgp212.UV
end

section
noncomputable section
namespace Bgp212.UV
open B2 (Row Series scaleP massP evalZ sum_pairs conv)
abbrev Split := List ℕ × List ℕ
def orderCount (a : List ℕ) : ℕ :=
  a.length.factorial / (a.dedup.map (fun e => (a.count e).factorial)).prod
def localFactor (p : Split) : ℕ := orderCount p.1 * A3.baseMass p.2.length p.2
def copies (s : ℕ) (p : Split) : ℕ :=
  fastChoose s p.1.length * fastChoose (44-s) p.2.length
def coeffN (s : ℕ) (p : Split) := localFactor p * copies s p
lemma orderCount_spec (a : List ℕ) : orderCount a = nmon a a.length := by
  rw [orderCount,nmon,repeats,← List.toFinset_dedup (l:=a),List.prod_toFinset _ (List.nodup_dedup _)]
  simp
lemma coeffN_spec (s : ℕ) (p : Split) :
    coeffN s p = nmon p.1 s * nmon p.2 (44-s) * B2.shapeFac p.2 := by
  rw [coeffN,localFactor,copies,fastChoose,fastChoose,orderCount_spec,A3.baseMass_spec,
    ← Nat.choose_eq_descFactorial_div_factorial,← Nat.choose_eq_descFactorial_div_factorial,
    nmon_choose p.1 s,nmon_choose p.2 (44-s)]
  ring

def stream (s k : ℕ) (rs : List Row) : Series :=
  rs.flatMap fun r => (keep k r.1).flatMap fun p =>
    scaleP (coeffN s p) (blend (44-k) p.1 r.2)
def joint (b k : ℕ) (r : Row) (p : Split) : ℤ :=
  blockAt b (44-k) r.2 * ((fastPowers b p.1 * localFactor p : ℕ):ℤ)
def jointNorm (r : Row) (p : Split) : ℕ := massP r.2 * (fastPowers 1 p.1 * localFactor p)
def contract (b s k : ℕ) (rs : List Row) : ℤ :=
  (rs.map fun r =>
    ((keep k r.1).map fun p => joint b k r p * (copies s p : ℤ)).sum).sum
def normContract (s k : ℕ) (rs : List Row) : ℕ :=
  (rs.map fun r =>
    ((keep k r.1).map fun p => jointNorm r p * copies s p).sum).sum

lemma eval_stream (b s k : ℕ) (rs : List Row) :
    evalZ b (stream s k rs) = contract b s k rs := by
  unfold stream contract
  rw [evalZ,sum_pairs]
  apply congrArg List.sum
  refine List.map_congr_left (fun r _ => ?_)
  rw [sum_pairs]
  apply congrArg List.sum
  refine List.map_congr_left (fun p _ => ?_)
  change evalZ b (scaleP _ _) = _
  rw [B2.eval_scaleP, eval_blend, joint,coeffN]
  push_cast
  ring
lemma norm_stream (s k : ℕ) (rs : List Row) :
    massP (stream s k rs) = normContract s k rs := by
  simp only [stream,B2.mass_flat,B2.mass_scaleP,mass_blend,normContract,
    jointNorm,coeffN,mul_assoc]

lemma trace_flat {α : Type} (d : ℕ) (K : Slice) (l : List α) (f : α → Series) :
    trace d K (l.flatMap f) = (l.map fun x => trace d K (f x)).sum := by
  simp only [trace,atDigit_conv,sum_pairs]
lemma trace_scale (d : ℕ) (K : Slice) (n : ℕ) (p : Series) :
    trace d K (scaleP n p) = (n:ℤ) * trace d K p := by
  simp only [trace,atDigit_conv,scaleP,List.map_map,Function.comp_def]
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left (fun _ _ => by ring))

def okayRows (rs : List Row) := ∀ r ∈ rs, ∀ t ∈ r.2, B2.deg r.1 + t.1 ≤ 44
lemma trace_stream (s k : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (rs : List Row) (h : okayRows rs) :
    trace (44-k) (fun e i => F e i k) (stream s k rs) = uv_component s k F rs := by
  simp only [stream,trace_flat,trace_scale,uv_component]
  apply congrArg List.sum
  refine List.map_congr_left (fun r hr => ?_)
  apply congrArg List.sum
  refine List.map_congr_left (fun p hp => ?_)
  rw [coeffN_spec,blend_spec]
  intro t ht
  have hh := h r hr t ht
  rw [uv_deg] at hh
  obtain ⟨hmem,he⟩ := List.mem_filter.mp hp
  have hk := (of_decide_eq_true he).2
  have hd := deg_split (b:=p.1) (c:=p.2) hmem
  omega

def encodedSlab (b d : ℕ) (K : Slice) : ℤ :=
  ((slab d K).map fun x => x.2 * (↑(b^x.1 : ℕ) : ℤ)).sum
def checkValue (b s k : ℕ) (K : Slice) (rs : List Row) : ℤ :=
  extract b (44-k) (contract b s k rs * encodedSlab b (44-k) K)
def checkBound (s k : ℕ) (K : Slice) (rs : List Row) : ℕ :=
  2 * (normContract s k rs * massP (slab (44-k) K))

theorem check_spec (b s k : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (K : Slice)
    (rs : List Row) (hr : okayRows rs)
    (hk : ∀ e i, e+i ≤ 44-k → K e i = F e i k)
    (hb : checkBound s k K rs < b) :
    checkValue b s k K rs = uv_component s k F rs := by
  have hs : slab (44-k) K = slab (44-k) (fun e i => F e i k) := by
    unfold slab
    refine List.flatMap_congr fun e he => ?_
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp he
    have := List.mem_range.mp hi
    rw [hk e i (by omega)]
  have he : encodedSlab b (44-k) K = evalZ b (slab (44-k) K) := by
    simp only [encodedSlab,evalZ,Nat.cast_pow]
  unfold checkBound at hb
  rw [← norm_stream,hs] at hb
  rw [checkValue,he,hs,← eval_stream,extract_spec _ _ _ _ hb, trace_stream s k F rs hr]

end Bgp212.UV
end
end

section
noncomputable section
namespace Bgp212.UV

private lemma list_sum_comm {α : Type} (xs : List α) (g : ℕ → α → ℤ) :
    (∑ i ∈ Finset.range 21, (xs.map (g i)).sum) =
    (xs.map fun x => ∑ i ∈ Finset.range 21, g i x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

lemma even_deg_list {a : List ℕ} (h : ∀ x ∈ a, Even (x+1)) : Even (deg a) := by
  induction a with
  | nil => exact ⟨0,rfl⟩
  | cons x a ih =>
    exact (h x (by simp)).add (ih (fun t ht => h t (List.mem_cons_of_mem x ht)))

lemma right_degree {a : List ℕ} (ha : deg a ≤ 40 ∧ ∀ x ∈ a, Even (x+1))
    {p : List ℕ × List ℕ} (hp : p ∈ splits a) : deg p.2 ≤ 40 ∧ Even (deg p.2) := by
  have hd : deg p.1 + deg p.2 = deg a := deg_split hp
  have e := (splits_spec a _).mp (List.mem_map_of_mem (f:=key) hp)
  change (p.1 : Bag) + (p.2 : Bag) = (a : Bag) at e
  refine ⟨by have := ha.1; omega, even_deg_list ?_⟩
  intro x hx
  apply ha.2
  change x ∈ (a : Bag)
  rw [← e]
  exact Multiset.mem_add.mpr (Or.inr hx)

private def price (s : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (r : B2.Row)
    (k : ℕ) (p : List ℕ × List ℕ) :=
  ((nmon p.1 s * nmon p.2 (44-s) * B2.shapeFac p.2 : ℕ) : ℤ) *
    (r.2.map fun z => z.2 * applyT p.1 (fun u => F z.1 u k) 0).sum

private lemma price_kept (s : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (r : B2.Row) (k : ℕ) :
    ((keep k r.1).map (price s F r k)).sum =
    ((splits r.1).map fun p =>
      if p.1.length ≤ 8 ∧ deg p.2 = k then price s F r k p else 0).sum := by
  rw [List.sum_map_ite]
  simp [keep]

private lemma price_group (s : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (r : B2.Row)
    (hs : s ≤ 8) (hr : deg r.1 ≤ 40 ∧ ∀ x ∈ r.1, Even (x+1)) :
    ((splits r.1).map fun p => price s F r (deg p.2) p).sum =
    ∑ i ∈ Finset.range 21, ((keep (2*i) r.1).map (price s F r (2*i))).sum := by
  simp_rw [price_kept]
  rw [list_sum_comm]
  apply congrArg List.sum
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨hle,⟨i,he⟩⟩ := right_degree hr hp
  have hi : i ∈ Finset.range 21 := Finset.mem_range.mpr (by omega)
  by_cases hc : p.1.length ≤ 8
  · rw [Finset.sum_eq_single_of_mem i hi]
    · rw [ite_eq_left ⟨hc,by omega⟩,show deg p.2 = 2*i by omega]
    · intro j _ hj
      exact ite_eq_right fun eq => hj (by have := eq.2; omega)
  · have h0 : nmon p.1 s = 0 := by rw [nmon,ite_eq_right (by omega)]
    simp [price,hc,h0]

theorem sum_components (s : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (rs : List B2.Row)
    (hs : s ≤ 8) (hr : ∀ r ∈ rs, deg r.1 ≤ 40 ∧ ∀ x ∈ r.1, Even (x+1)) :
    Bgp212Simplex.rowsZ (fun a e => A3.eval s 0 (44-s) a (F e) 0 0) rs =
      ∑ i ∈ Finset.range 21, uv_component s (2*i) F rs := by
  rw [uv_rows]
  unfold uv_component
  rw [list_sum_comm]
  exact congrArg List.sum (List.map_congr_left fun r h => price_group s F r hs (hr r h))


end Bgp212.UV
end
end

section
namespace Bgp212.UV

/-- Prune a multiplicity allocation as soon as the remaining length or either
    degree budget would be exceeded. No list of full splits is materialized. -/
def boundedAux (a : List ℕ) : List ℕ → ℕ → ℕ → ℕ → List (List ℕ × List ℕ)
  | [], _, _, k => if k = 0 then [([],[])] else []
  | e :: es, l, j, k =>
    let m := a.count e
    (List.range (m+1)).flatMap fun i =>
      let u := i*(e+1)
      let v := (m-i)*(e+1)
      if i ≤ l ∧ u ≤ j ∧ v ≤ k then
        (boundedAux a es (l-i) (j-u) (k-v)).map fun p =>
          (List.replicate i e ++ p.1, List.replicate (m-i) e ++ p.2)
      else []

def fastKeep (k : ℕ) (a : List ℕ) :=
  boundedAux a a.dedup 8 (deg a-k) k

lemma deg_prepend (i e : ℕ) (p : List ℕ) :
    deg (List.replicate i e ++ p) = i*(e+1) + deg p := by
  simp only [deg,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate_nat,
    Nat.succ_eq_add_one]

theorem boundedAux_spec (a es : List ℕ) (l j k : ℕ) :
    boundedAux a es l j k =
    (splitAux a es).filter fun p => decide (p.1.length ≤ l ∧ deg p.1 ≤ j ∧ deg p.2 = k) := by
  induction es generalizing l j k with
  | nil =>
    by_cases hk : k = 0
    · simp [boundedAux,splitAux,hk,deg]
    · simp [boundedAux,splitAux,hk,deg,Ne.symm hk]
  | cons e es ih =>
    simp only [boundedAux,splitAux,List.filter_flatMap,List.filter_map]
    apply List.flatMap_congr
    intro i _
    split
    · rename_i h
      rw [ih]
      apply congrArg (List.map _)
      apply List.filter_congr
      intro p _
      simp only [Function.comp_apply,decide_eq_decide,deg_prepend,List.length_append,
        List.length_replicate]
      omega
    · rename_i h
      symm
      rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
      intro p _
      simp only [Function.comp_apply,decide_eq_true_iff,deg_prepend,List.length_append,
        List.length_replicate]
      omega

theorem fastKeep_spec (k : ℕ) (a : List ℕ) : fastKeep k a = keep k a := by
  rw [fastKeep,boundedAux_spec,keep,splits]
  apply List.filter_congr
  intro p hp
  have h : deg p.1 + deg p.2 = deg a := deg_split hp
  rw [decide_eq_decide]
  omega


end Bgp212.UV
end

section
namespace Bgp212.R4
open Finset

/-- The ordinary shifted power sum. -/
theorem deriv_fst (d b e : ℕ) :
    (∑ i ∈ range (e+1), e.descFactorial i * d^(e-i) * b^i) = (deriv d b e).1 := by
  induction e with
  | zero => simp [deriv]
  | succ e ih =>
    rw [sum_range_succ',deriv]
    dsimp only
    rw [← ih,mul_sum]
    congr 1
    · refine sum_congr rfl (fun i _ => ?_)
      rw [Nat.succ_descFactorial_succ,Nat.succ_sub_succ_eq_sub,pow_succ]
      ring
    · simp

/-- Euler differentiation multiplies the coefficient of the ith power by i. -/
theorem deriv_snd (d b e : ℕ) :
    (∑ i ∈ range (e+1), e.descFactorial i * d^(e-i) * i * b^i) = (deriv d b e).2 := by
  induction e with
  | zero => simp [deriv]
  | succ e ih =>
    rw [sum_range_succ',deriv]
    dsimp only
    rw [mul_zero,zero_mul,add_zero,← deriv_fst,← ih,← sum_add_distrib,mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Nat.succ_descFactorial_succ,Nat.succ_sub_succ_eq_sub,pow_succ]
    ring

private lemma deriv_pick (d b e : ℕ) (q : Bool) :
    (∑ i ∈ range (e+1),
      e.descFactorial i * d^(e-i) * (if q then i else 1) * b^i) =
      (if q then (deriv d b e).2 else (deriv d b e).1) := by
  cases q
  · simpa using deriv_fst d b e
  · exact deriv_snd d b e

theorem shifted_eval (z d stride : ℕ) (q : Bool) (r : B2.Series) :
    B2.evalZ z (shifted d stride q r) = cod d (z^stride) q r := by
  rw [B2.evalZ,shifted,B2.sum_pairs,cod]
  apply congrArg List.sum
  refine List.map_congr_left (fun x _ => ?_)
  rw [List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  dsimp only [Function.comp_apply]
  rw [← deriv_pick,Nat.cast_sum,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  cases q <;> simp [P3.weight,pow_mul] <;> ring

theorem shifted_mass (d stride : ℕ) (q : Bool) (r : B2.Series) :
    B2.massP (shifted d stride q r) = codMass d q r := by
  rw [B2.massP,shifted,B2.sum_pairs,codMass]
  apply congrArg List.sum
  refine List.map_congr_left (fun x _ => ?_)
  rw [List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  dsimp only [Function.comp_apply]
  rw [← deriv_pick,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  cases q <;> simp [P3.weight,Int.natAbs_mul,Int.natAbs_pow,mul_assoc]

end Bgp212.R4
end

section
noncomputable section
namespace Bgp212.UV
open B2 (Row)
def priceSlice (s k : ℕ) : Slice := fun e i => P3.evalLower s 0 e i k
def component (s k : ℕ) (rs : List Row) := uv_component s k (C3.lowerKernel s 0) rs
def check (s k : ℕ) (rs : List Row) (v : ℤ) : Prop :=
  checkBound s k (priceSlice s k) rs < rad ∧
    checkValue rad s k (priceSlice s k) rs = v
instance (s k : ℕ) (rs : List Row) (v : ℤ) : Decidable (check s k rs v) := by
  unfold check; infer_instance

theorem check_ok {s k : ℕ} {rs : List Row} {v : ℤ} (h1 : 1 ≤ s) (h2 : s ≤ 8) (h3 : k ≤ 40)
    (hr : okayRows rs) (h : check s k rs v) : component s k rs = v := by
  have hc : ∀ e i, e+i ≤ 44-k → priceSlice s k e i = C3.lowerKernel s 0 e i k :=
    fun e i _ => P3.evalLower_spec s 0 e i k h1 h2 (by decide) (by omega)
  exact (check_spec rad s k (C3.lowerKernel s 0) _ _ hr hc h.1).symm.trans h.2

theorem lower_components (s : ℕ) (hs : s ≤ 8) (hm : C3.isSquare SquareH.rows) :
    rowZ s 0 = ∑ i ∈ Finset.range 21, component s (2*i) SquareH.rows := by
  rw [rowZ,C3.lift_price _ _ _ hm]
  have h : B2.shapePrice (head 44 s) (tail 44 s 0) =
      fun a e => A3.eval s 0 (44-s) a (C3.lowerKernel s 0 e) 0 0 := by
    funext c e
    rw [C3.shapePrice_eq _ _ (head_disj ..),head_card (by omega),tail_card (by omega)]
    rfl
  rw [h,sum_components s _ _ hs rows_bounds]
  rfl


end Bgp212.UV
end
end

section
namespace Bgp212.UV
open B2 (Row)
def direct (s k : ℕ) (rs : List Row) : ℤ :=
  (rs.map fun r =>
    ((fastKeep k r.1).map fun p => joint rad k r p * (copies s p : ℤ)).sum).sum
def directNorm (s k : ℕ) (rs : List Row) : ℕ :=
  (rs.map fun r =>
    ((fastKeep k r.1).map fun p => jointNorm r p * copies s p).sum).sum
def done (s k : ℕ) (rs : List Row) (v : ℤ) : Prop :=
  2 * (directNorm s k rs * B2.massP (slab (44-k) (priceSlice s k))) < rad ∧
  extract rad (44-k) (direct s k rs * encodedSlab rad (44-k) (priceSlice s k)) = v
instance (s k : ℕ) (rs : List Row) (v : ℤ) : Decidable (done s k rs v) := by
  unfold done; infer_instance
theorem done_ok {s k : ℕ} {rs : List Row} {v : ℤ} (h1 : 1 ≤ s) (h2 : s ≤ 8) (h3 : k ≤ 40)
    (hr : okayRows rs) (h : done s k rs v) : component s k rs = v := by
  apply check_ok h1 h2 h3 hr
  simpa only [done,directNorm,direct,fastKeep_spec,check,checkBound,normContract,
    checkValue,contract] using h

end Bgp212.UV
end

section
namespace Bgp212.UV
open B2 (Series Row)

def horner (b : ℕ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (b:ℤ) * horner b f n + f n
def scanMass (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scanMass f n + (f n).natAbs
lemma horner_spec (b : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    horner b f n = ∑ i ∈ Finset.range n, f i * ((b : ℤ)^(n-1-i)) := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,Finset.sum_range_succ, Finset.mul_sum,
      show n+1-1-n=0 by omega,pow_zero,mul_one]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    rw [show n+1-1-i=n-1-i+1 by omega,pow_succ]
    ring
lemma scanMass_spec (f : ℕ → ℤ) (n : ℕ) :
    scanMass f n = ∑ i ∈ Finset.range n, (f i).natAbs := by
  induction n with
  | zero => simp [scanMass]
  | succ n ih => rw [scanMass,ih,Finset.sum_range_succ]

def dense (b d : ℕ) (K : Slice) : ℤ :=
  horner (b^(d+1)) (fun e => horner b (K e) (d+1-e) * (↑(b^(e+1):ℕ):ℤ)) (d+1)
def slabMass (d : ℕ) (K : Slice) :=
  ((List.range (d+1)).map (fun e => scanMass (K e) (d+1-e))).sum
lemma dense_spec (b d : ℕ) (K : Slice) :
    dense b d K = encodedSlab b d K := by
  rw [dense,horner_spec,encodedSlab,slab,B2.sum_pairs,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [horner_spec,Finset.sum_mul,Finset.sum_mul,List.map_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have he' := Finset.mem_range.mp he
  have hi' := Finset.mem_range.mp hi
  simp only [Function.comp_apply,Nat.cast_pow,mul_assoc,← pow_mul,← pow_add]
  congr 2
  unfold index topDigit
  have hp : (d+1-e-1-i)+(e+1)=d+1-i := by omega
  have hm : (d+1)*(d+1-1-e)+(d+1)*e = (d+1)*d := by
    rw [← Nat.mul_add,show d+1-1-e+e=d by omega]
  rw [show (d+1)*(d+1)=(d+1)*d+(d+1) by ring]
  omega
lemma slabMass_spec (d : ℕ) (K : Slice) : slabMass d K = B2.massP (slab d K) := by
  rw [slabMass,slab,B2.mass_flat]
  apply congrArg List.sum
  refine List.map_congr_left fun e _ => ?_
  rw [scanMass_spec,B2.massP,List.map_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

def amt (s : ℕ) (p : Split) : ℕ :=
  fastChoose s p.1.length * orderCount p.1 * A3.baseMass (44-s) p.2
lemma amt_spec (s : ℕ) (p : Split) : amt s p = coeffN s p := by
  rw [amt, coeffN_spec, A3.baseMass_spec,orderCount_spec,fastChoose,
      ← Nat.choose_eq_descFactorial_div_factorial,← nmon_choose, mul_assoc]
def multiple (b s : ℕ) (p : Split) : ℕ :=
  if p.1.length ≤ s then fastPowers b p.1 * amt s p else 0
lemma multiple_spec (b s : ℕ) (p : Split) :
    multiple b s p = fastPowers b p.1 * localFactor p * copies s p := by
  rw [multiple,amt_spec,coeffN,← mul_assoc]
  split
  · rfl
  next h =>
    have hz : fastChoose s p.1.length = 0 := by
      rw [fastChoose,← Nat.choose_eq_descFactorial_div_factorial,Nat.choose_eq_zero_of_lt (by omega)]
    simp [copies,hz]

def atoms (b s k : ℕ) (l : List ℕ) : ℕ :=
  ((fastKeep k l).map (multiple b s)).sum
def smallValue (s k : ℕ) (rs : List Row) : ℤ :=
  (rs.map fun r => (atoms rad s k r.1 : ℤ) * blockAt rad (44-k) r.2).sum
def smallBound (s k : ℕ) (rs : List Row) : ℕ :=
  (rs.map fun r => atoms 1 s k r.1 * B2.massP r.2).sum
lemma smallValue_spec (s k : ℕ) (rs : List Row) : smallValue s k rs = direct s k rs := by
  unfold smallValue direct
  apply congrArg List.sum
  refine List.map_congr_left (fun r _ => ?_)
  have hz (l : List Split) : (((l.map (multiple rad s)).sum : ℕ) : ℤ) =
      (l.map fun x => (multiple rad s x : ℤ)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,ih]
  rw [atoms,hz,← List.sum_map_mul_right]
  apply congrArg List.sum
  refine List.map_congr_left (fun p _ => ?_)
  rw [multiple_spec,joint]
  push_cast
  ring
lemma smallBound_spec (s k : ℕ) (rs : List Row) : smallBound s k rs = directNorm s k rs := by
  unfold smallBound directNorm
  apply congrArg List.sum
  refine List.map_congr_left (fun r _ => ?_)
  rw [atoms,← List.sum_map_mul_right]
  apply congrArg List.sum
  refine List.map_congr_left (fun p _ => ?_)
  rw [multiple_spec,jointNorm]
  ring

def stepOK (s k : ℕ) (rs : List Row) (v : ℤ) : Prop :=
  2 * (smallBound s k rs * slabMass (44-k) (priceSlice s k)) < rad ∧
  extract rad (44-k) (smallValue s k rs * dense rad (44-k) (priceSlice s k)) = v
instance (s k : ℕ) (rs : List Row) (v : ℤ) : Decidable (stepOK s k rs v) := by
  unfold stepOK; infer_instance
theorem stepOK_spec (s k : ℕ) (rs : List Row) (v : ℤ) :
    stepOK s k rs v ↔ done s k rs v := by
  simp only [stepOK,done,smallBound_spec,slabMass_spec,smallValue_spec,dense_spec]

end Bgp212.UV
end
