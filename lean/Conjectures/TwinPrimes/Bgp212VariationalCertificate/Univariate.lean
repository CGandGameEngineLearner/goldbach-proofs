import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Square
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Translated

section
namespace Bgp212.J2

def cnt (n : ℕ) (a : List ℕ) (u : ℕ) : ℕ :=
  if u == 0 then n else a.countP (fun e => decide (u ≤ e+1))

def height : List ℕ → ℕ
  | [] => 0
  | e::a => max (e+1) (height a)

def pairs (n : ℕ) (a : List ℕ) (u v : ℕ) : ℕ :=
  cnt n a u * cnt n a v - cnt n a (max u v)

def single (a : List ℕ) (t : ℕ) : ℕ :=
  A3.baseMass 43 a * 82^t * cnt 43 a t / (43 * t.factorial)

def double (a : List ℕ) (u v : ℕ) : ℕ :=
  A3.baseMass 43 a * 82^(u+v) * pairs 43 a u v /
    (1806 * u.factorial * v.factorial)

def coeff (b : ℕ) (a : List ℕ) (t : ℕ) : ℕ :=
  if b == 1 then single a t
  else ((List.range (t+1)).map fun u => double a u (t-u)).sum

def limit (b : ℕ) (a : List ℕ) : ℕ := min (B2.deg a) (b * height a)

def packet (b : ℕ) (μ : List ℕ) : List (ℕ × ℤ) :=
  ((List.range (limit b μ + 1)).map fun t =>
    (B2.deg μ - t, (coeff b μ t : ℤ))).filter fun z => z.2 != 0

def small (b : ℕ) (c : List ℕ) : B2.Series := packet b c

theorem packet_bound (b : ℕ) (μ : List ℕ) :
    ∀ p ∈ packet b μ, p.1 ≤ B2.deg μ := by
  intro p h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact Nat.sub_le _ _

theorem small_bound (b : ℕ) (c : List ℕ) (_hb : b = 1 ∨ b = 2) :
    ∀ x ∈ small b c, x.1 ≤ B2.deg c :=
  packet_bound b c

end Bgp212.J2
end

section
noncomputable section
namespace Bgp212.J2
open MonoSym Finset

def pick (m : ℕ) (a : List ℕ) (u : ℕ) :=
  ∑ r ∈ choices a, if u ≤ r then nmon (dropExp a r) m else 0

def pick2 (m : ℕ) (a : List ℕ) (u v : ℕ) :=
  ∑ r ∈ choices a, if u ≤ r then pick m (dropExp a r) v else 0

lemma word_cnt {n : ℕ} {a : List ℕ} {p : Fin n → ℕ} (hp : p ∈ words n a) (u : ℕ) :
    (∑ j, if u ≤ p j then 1 else 0) = cnt n a u := by
  by_cases h : u = 0
  · simp [cnt,h]
  have he : ((List.ofFn p).filterMap digit).Perm a := Multiset.coe_eq_coe.mp (mem_words.mp hp)
  rw [cnt,ite_eq_right (by simpa using h),
    ← he.countP_eq (fun e => decide (u ≤ e+1)), List.countP_filterMap,List.countP_ofFn,
    Finset.card_filter]
  refine sum_congr rfl fun j _ => ?_
  cases x : p j with
  | zero => simp [digit,h]
  | succ k => simp [digit]

lemma pick_eq (m : ℕ) (a : List ℕ) (u : ℕ) :
    (m+1) * pick m a u = nmon a (m+1) * cnt (m+1) a u := by
  let f := fun (p : Fin (m+1) → ℕ) (j : Fin (m+1)) =>
    if u ≤ p j then 1 else (0 : ℕ)
  have hl : (∑ p ∈ words (m+1) a, f p (Fin.last m)) = pick m a u := by
    have h := A3.word_split (n:=m) a (fun p => (f p (Fin.last m) : ℤ))
    apply Int.natCast_inj.mp
    rw [Nat.cast_sum,h,pick,Nat.cast_sum]
    apply sum_congr rfl
    intro r hr
    by_cases hu : u ≤ r <;> simp [f,words_card,hu]
  have hall (i : Fin (m+1)) : (∑ p ∈ words (m+1) a, f p i) = pick m a u := by
    rw [← hl]
    let σ := Equiv.swap (Fin.last m) i
    refine sum_nbij' (fun p => p ∘ σ) (fun p => p ∘ σ.symm) ?_ ?_
      (fun p _ => by ext; simp) (fun p _ => by ext; simp) ?_
    · intro p hp; rw [mem_words,bag_comp,mem_words.mp hp]
    · intro p hp; rw [mem_words,bag_comp,mem_words.mp hp]
    · intro p _; simp [f,σ]
  calc
    (m+1) * pick m a u = ∑ i : Fin (m+1), ∑ p ∈ words (m+1) a, f p i := by
      simp [hall]
    _ = ∑ p ∈ words (m+1) a, ∑ i, f p i := sum_comm
    _ = _ := by
      rw [sum_const_nat (m:=cnt (m+1) a u) (fun p hp => word_cnt hp u),words_card]

lemma cnt_drop {a : List ℕ} {r : ℕ} (hr : r ∈ choices a) (m v : ℕ) :
    cnt (m+1) a v = cnt m (dropExp a r) v + (if v ≤ r then 1 else 0) := by
  by_cases h : v = 0
  · simp [cnt,h]
  simp only [cnt,beq_iff_eq,h,ite_false]
  cases r with
  | zero => simp [dropExp,h]
  | succ e =>
    have he : e ∈ a := by simpa [choices] using hr
    rw [dropExp, (List.perm_cons_erase he).countP_eq (fun z => decide (v ≤ z+1))]
    simp [List.countP_cons]

lemma two_parts (m : ℕ) (a : List ℕ) (u v : ℕ) :
    pick (m+1) a u * cnt (m+2) a v = (m+1) * pick2 m a u v + pick (m+1) a (max u v) := by
  unfold pick2
  rw [pick,sum_mul,mul_sum,pick,← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [cnt_drop hr (m+1) v]
  by_cases h : u ≤ r <;> by_cases k : v ≤ r <;> simp [h,k,mul_add,pick_eq,max_le_iff]

lemma pick2_eq (m : ℕ) (a : List ℕ) (u v : ℕ) :
    ((m+2)*(m+1)) * pick2 m a u v = nmon a (m+2) * pairs (m+2) a u v := by
  rw [pairs,Nat.mul_sub,← mul_assoc (nmon _ _) (cnt _ _ u),← pick_eq,← pick_eq,
    mul_assoc, mul_assoc, ← Nat.mul_sub]
  congr 1
  rw [two_parts,Nat.add_sub_cancel]

end Bgp212.J2
end
end

section
namespace Bgp212.J2

def line (h B r : ℕ) : ℕ :=
  ((List.range (r+1)).map fun u => 82^u * (h.factorial / u.factorial) * B^(h-u)).sum

def total (n : ℕ) (a : List ℕ) (f : ℕ → ℕ) : ℕ :=
  (n-a.length)*f 0 + (a.map (fun e => f (e+1))).sum

def rect (b : ℕ) (a : List ℕ) (f : ℕ → ℕ) : ℕ :=
  let s := total 43 a f
  if b == 1 then s else s*s - total 43 a (fun x => f x * f x)

def direct (b : ℕ) (a : List ℕ) (B : ℕ) : ℕ :=
  let h := height a
  let d := B2.deg a
  let denom := if b == 1 then 43*h.factorial else 1806*h.factorial*h.factorial
  A3.baseMass 43 a * rect b a (line h B) * B^(d-b*h) /
    (denom * B^(b*h-d))

end Bgp212.J2
end

section
noncomputable section
namespace Bgp212.J2
open MonoSym Finset

def shiftN (r t : ℕ) := if t ≤ r then r.descFactorial (r-t) * 82^t else 0

def raw (m : ℕ) (a : List ℕ) (t : ℕ) :=
  ∑ r ∈ choices a, shiftN r t * (nmon (dropExp a r) m * B2.shapeFac (dropExp a r))

def raw2 (m : ℕ) (a : List ℕ) (u v : ℕ) :=
  ∑ r ∈ choices a, shiftN r u * raw m (dropExp a r) v

lemma fac_drop {a : List ℕ} {r : ℕ} (hr : r ∈ choices a) :
    r.factorial * B2.shapeFac (dropExp a r) = B2.shapeFac a := by
  cases r with
  | zero => simp [dropExp]
  | succ e =>
    have he : e ∈ a := by simpa [choices] using hr
    exact ((List.perm_cons_erase he).map (fun d => (d+1).factorial)).prod_eq.symm

lemma shiftN_mul {a : List ℕ} {r : ℕ} (hr : r ∈ choices a) (t : ℕ) :
    t.factorial * shiftN r t * B2.shapeFac (dropExp a r) =
      if t ≤ r then 82^t * B2.shapeFac a else 0 := by
  by_cases ht : t ≤ r
  · have h := Nat.factorial_mul_descFactorial (show r-t ≤ r by omega)
    rw [show r-(r-t) = t by omega] at h
    rw [shiftN,ite_eq_left ht,ite_eq_left ht,← mul_assoc,h,
      mul_comm r.factorial, mul_assoc,fac_drop hr]
  · simp [shiftN,ht]

lemma raw_mul (m : ℕ) (a : List ℕ) (t : ℕ) :
    t.factorial * raw m a t = 82^t * B2.shapeFac a * pick m a t := by
  rw [raw,pick,mul_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  calc
    _ = (t.factorial * shiftN r t * B2.shapeFac (dropExp a r)) * nmon (dropExp a r) m := by ring
    _ = _ := by rw [shiftN_mul hr]; split <;> simp

lemma raw2_mul (m : ℕ) (a : List ℕ) (u v : ℕ) :
    u.factorial * v.factorial * raw2 m a u v =
      82^(u+v) * B2.shapeFac a * pick2 m a u v := by
  rw [raw2,pick2,mul_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  calc
    _ = u.factorial * shiftN r u * (v.factorial * raw m (dropExp a r) v) := by ring
    _ = (u.factorial * shiftN r u * B2.shapeFac (dropExp a r)) *
          (82^v * pick m (dropExp a r) v) := by rw [raw_mul]; ring
    _ = _ := by rw [shiftN_mul hr, pow_add]; split <;> ring

lemma single_eq (a : List ℕ) (t : ℕ) : single a t = raw 42 a t := by
  have h : 43 * pick 42 a t = nmon a 43 * cnt 43 a t := pick_eq 42 a t
  rw [single,A3.baseMass_spec]
  apply Nat.div_eq_of_eq_mul_right (by positivity)
  rw [mul_assoc 43,raw_mul]
  calc
    _ = B2.shapeFac a * 82^t * (nmon a 43 * cnt 43 a t) := by ring
    _ = _ := by rw [← h]; ring

lemma double_eq (a : List ℕ) (u v : ℕ) : double a u v = raw2 41 a u v := by
  have h : 1806 * pick2 41 a u v = nmon a 43 * pairs 43 a u v := pick2_eq 41 a u v
  rw [double,A3.baseMass_spec]
  apply Nat.div_eq_of_eq_mul_right (by positivity)
  rw [mul_assoc 1806, mul_assoc 1806,raw2_mul]
  calc
    _ = B2.shapeFac a * 82^(u+v) * (nmon a 43 * pairs 43 a u v) := by ring
    _ = _ := by rw [← h]; ring

end Bgp212.J2
end
end

section
noncomputable section
namespace Bgp212.J2
open MonoSym Finset

def mark (m : ℕ) (f : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | 0, a => nmon a m
  | b+1, a => ∑ r ∈ choices a, f r * mark m f b (dropExp a r)

lemma sum_digits (l : List ℕ) (f : ℕ → ℕ) :
    (l.map f).sum = l.count 0 * f 0 + ((l.filterMap digit).map fun e => f (e+1)).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    cases r with
    | zero => rw [List.filterMap_cons_none (by rfl)]; simp [ih,add_mul]; omega
    | succ r => simp [digit,ih]; omega

lemma word_total {n : ℕ} {a : List ℕ} {p : Fin n → ℕ}
    (hp : p ∈ words n a) (f : ℕ → ℕ) :
    (∑ i, f (p i)) = total n a f := by
  have h := mem_words.mp hp
  have he : ((List.ofFn p).filterMap digit).Perm a := Multiset.coe_eq_coe.mp h
  have hz := zero_bag p
  rw [h,Multiset.coe_card] at hz
  rw [← List.sum_ofFn,show (fun i => f (p i)) = f ∘ p from rfl,← List.map_ofFn,
    sum_digits, (he.map (fun e => f (e+1))).sum_eq,total]
  rw [show (List.ofFn p).count 0 = n-a.length by omega]

lemma mark_one (m : ℕ) (a : List ℕ) (f : ℕ → ℕ) :
    (m+1) * mark m f 1 a = nmon a (m+1) * total (m+1) a f := by
  have hl : (∑ p ∈ words (m+1) a, f (p (Fin.last m))) = mark m f 1 a := by
    have h := A3.word_split (n:=m) a (fun p => (f (p (Fin.last m)) : ℤ))
    apply Int.natCast_inj.mp
    rw [Nat.cast_sum,h,mark,Nat.cast_sum]
    refine sum_congr rfl fun r _ => ?_
    simp [words_card,mark,mul_comm]
  have hall (i : Fin (m+1)) : (∑ p ∈ words (m+1) a, f (p i)) = mark m f 1 a := by
    rw [← hl]
    let σ := Equiv.swap (Fin.last m) i
    refine sum_nbij' (fun p => p ∘ σ) (fun p => p ∘ σ.symm) ?_ ?_
      (fun p _ => by ext; simp) (fun p _ => by ext; simp) ?_
    · intro p hp; rw [mem_words,bag_comp,mem_words.mp hp]
    · intro p hp; rw [mem_words,bag_comp,mem_words.mp hp]
    · intro p _; simp [σ]
  calc
    (m+1) * mark m f 1 a = ∑ i : Fin (m+1), ∑ p ∈ words (m+1) a, f (p i) := by
      simp [hall]
    _ = ∑ p ∈ words (m+1) a, ∑ i, f (p i) := sum_comm
    _ = _ := by
      rw [sum_const_nat (m:=total (m+1) a f) (fun p hp => word_total hp f),words_card]

lemma total_drop {a : List ℕ} {r : ℕ} {n : ℕ} (hr : r ∈ choices a)
    (hm : nmon (dropExp a r) n ≠ 0) (f : ℕ → ℕ) :
    total (n+1) a f = f r + total n (dropExp a r) f := by
  cases r with
  | zero =>
    have h : a.length ≤ n := by
      by_contra hn
      simp [dropExp,nmon,hn] at hm
    rw [total,dropExp,total, show n+1-a.length = 1+(n-a.length) by omega,add_mul,one_mul,add_assoc]
  | succ e =>
    have he : e ∈ a := by simpa [choices] using hr
    have hp := List.perm_cons_erase he
    rw [total,dropExp,total, hp.length_eq,List.length_cons,Nat.add_sub_add_right,
      (hp.map (fun e => f (e+1))).sum_eq,List.map_cons,List.sum_cons,add_left_comm]

lemma two_parts_total (m : ℕ) (a : List ℕ) (f : ℕ → ℕ) :
    mark (m+1) f 1 a * total (m+2) a f =
      (m+1) * mark m f 2 a + mark (m+1) (fun x => f x * f x) 1 a := by
  have step (k : ℕ) (g : ℕ → ℕ) (b : ℕ) : mark k g (b+1) a =
      ∑ r ∈ choices a, g r * mark k g b (dropExp a r) := by rw [mark]
  rw [step (m+1) f 0,step m f 1,step (m+1) (fun x => f x * f x) 0,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [mark, mul_left_comm (m+1),mark_one,mark]
  by_cases hm : nmon (dropExp a r) (m+1) = 0
  · simp [hm]
  · rw [total_drop hr hm]
    ring

lemma mark_two (m : ℕ) (a : List ℕ) (f : ℕ → ℕ) :
    ((m+2)*(m+1)) * mark m f 2 a =
      nmon a (m+2) * (total (m+2) a f * total (m+2) a f -
        total (m+2) a (fun x => f x * f x)) := by
  rw [Nat.mul_sub,← mul_assoc (nmon _ _) (total _ _ f),← mark_one,← mark_one,
    mul_assoc,mul_assoc,← Nat.mul_sub]
  congr 1
  rw [two_parts_total,Nat.add_sub_cancel]

end Bgp212.J2
end
end

section
noncomputable section
namespace Bgp212.J2
open MonoSym Finset

lemma degree_step {a : List ℕ} {r : ℕ} (h : r ∈ choices a) :
    deg a = r + deg (dropExp a r) := by
  cases r with
  | zero => simp [dropExp]
  | succ k => exact deg_erase (by simpa [choices] using h)

lemma reflected (r N : ℕ) (h : r ≤ N) (g : ℕ → ℤ) :
    (∑ x ∈ Finset.range (r+1), C3.stepWeight 82 r x * g x) =
      ∑ t ∈ Finset.range (N+1), (shiftN r t : ℤ) * g (r-t) := by
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  calc
    _ = ∑ t ∈ Finset.range (r+1), (shiftN r t : ℤ) * g (r-t) := by
      refine sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [← A3.transWeight_spec,A3.transWeight,shiftN,ite_eq_left (by omega : t ≤ r),
        show r-(r-t) = t by omega]
    _ = _ := by
      refine sum_subset (range_mono (by omega)) ?_
      intro t _ ht
      rw [mem_range] at ht
      simp [shiftN,show ¬ t ≤ r by omega]

lemma next_eval (b m : ℕ) (a : List ℕ) (F : A3.Weight) (i j N : ℕ) (hN : deg a ≤ N) :
    A3.eval 0 (b+1) m a F i j =
      ∑ t ∈ Finset.range (N+1), ∑ r ∈ choices a, (shiftN r t : ℤ) *
        A3.eval 0 b m (dropExp a r) F i (j+(r-t)) := by
  rw [sum_comm]
  have each (r : ℕ) (hr : r ∈ choices a) :
      (∑ t ∈ Finset.range (N+1), (shiftN r t : ℤ) * A3.eval 0 b m (dropExp a r) F i (j+(r-t))) =
      ∑ x ∈ Finset.range (r+1), C3.stepWeight 82 r x * A3.eval 0 b m (dropExp a r) F i (j+x) := by
    have hd := degree_step hr
    exact (reflected r N (by omega) (fun x => A3.eval 0 b m (dropExp a r) F i (j+x))).symm
  rw [sum_congr rfl each,A3.eval_succ_right,choices,sum_insert (by simp),sum_image Nat.succ_injective.injOn]
  simp [dropExp,C3.stepWeight]

lemma eval_one (m : ℕ) (a : List ℕ) (F : A3.Weight) (i j N : ℕ) (hN : deg a ≤ N) :
    A3.eval 0 1 m a F i j =
      ∑ t ∈ Finset.range (N+1), (raw m a t : ℤ) * F i (j+(deg a-t)) := by
  rw [next_eval 0 m a F i j N hN]
  refine sum_congr rfl fun t _ => ?_
  rw [raw,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  by_cases h : t ≤ r
  · have hd := degree_step hr
    rw [A3.eval_zero,Nat.cast_mul (shiftN r t), mul_assoc,
      show j+(r-t)+deg (dropExp a r) = j+(deg a-t) by omega]
  · simp [shiftN,h]

lemma eval_two (m : ℕ) (a : List ℕ) (F : A3.Weight) (i j : ℕ) :
    A3.eval 0 2 m a F i j =
      ∑ u ∈ Finset.range (deg a+1), ∑ v ∈ Finset.range (deg a-u+1),
        (raw2 m a u v : ℤ) * F i (j+(deg a-(u+v))) := by
  rw [next_eval 1 m a F i j (deg a) le_rfl]
  refine sum_congr rfl fun u _ => ?_
  simp only [raw2,Nat.cast_sum,Finset.sum_mul]
  rw [sum_comm (s:=Finset.range (deg a-u+1))]
  refine sum_congr rfl fun r hr => ?_
  by_cases h : u ≤ r
  · have hd := degree_step hr
    rw [eval_one m _ _ _ _ (deg a-u) (by omega),Finset.mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [Nat.cast_mul,mul_assoc]
    by_cases h' : v ≤ deg (dropExp a r)
    · rw [show j+(r-u)+(deg (dropExp a r)-v) = j+(deg a-(u+v)) by omega]
    · have hz : raw m (dropExp a r) v = 0 := by
        apply sum_eq_zero
        intro s hs
        have hds := degree_step hs
        simp [shiftN, show ¬ v ≤ s by omega]
      rw [hz]
      simp
  · simp [shiftN,h]

lemma triangle_sum (N : ℕ) (g : ℕ → ℕ → ℤ) :
    (∑ u ∈ Finset.range (N+1), ∑ v ∈ Finset.range (N-u+1), g u v) =
      ∑ t ∈ Finset.range (N+1), ∑ u ∈ Finset.range (t+1), g u (t-u) := by
  have outer (u : ℕ) (hu : u ∈ Finset.range (N+1)) :
      (∑ v ∈ Finset.range (N-u+1), g u v) =
      ∑ t ∈ Finset.range (N+1), if u ≤ t then g u (t-u) else 0 := by
    rw [← Finset.sum_filter]
    rw [mem_range] at hu
    refine sum_nbij' (fun v => u+v) (fun t => t-u) ?_ ?_ ?_ ?_ ?_
    · intro v hv; simp only [mem_range,mem_filter] at *; omega
    · intro t ht; simp only [mem_range,mem_filter] at *; omega
    · intro v _; omega
    · intro t ht; simp only [mem_filter,mem_range] at ht; omega
    · intro v _; rw [Nat.add_sub_cancel_left]
  rw [sum_congr rfl outer,sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_filter]
  have hs : (Finset.range (N+1)).filter (fun u => u ≤ t) = Finset.range (t+1) := by
    ext u; simp only [mem_range,mem_filter] at *; omega
  rw [hs]

end Bgp212.J2
end
end

section
namespace Bgp212.J2
open MonoSym Finset

lemma cnt_zero (a : List ℕ) (u : ℕ) (h : height a < u) : cnt 43 a u = 0 := by
  have hp : u ≠ 0 := by omega
  unfold cnt
  rw [ite_eq_right (by simpa using hp)]
  induction a with
  | nil => rfl
  | cons e l ih =>
    rw [height] at h
    rw [max_lt_iff] at h
    simp [ih h.2,not_le.mpr h.1]

lemma coeff_zero (b : ℕ) (hb : b = 1 ∨ b = 2) (a : List ℕ) (t : ℕ)
    (h : b * height a < t) : coeff b a t = 0 := by
  rcases hb with rfl|rfl
  · simp [coeff,single,cnt_zero a t (by omega)]
  · simp only [coeff,show (2 == 1) = false by decide, Bool.false_eq_true,ite_false]
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    have hp : height a < u ∨ height a < t-u := by omega
    rcases hp with hv|hv <;> simp [double,pairs,cnt_zero _ _ hv]

lemma whole (b : ℕ) (hb : b = 1 ∨ b = 2) (a : List ℕ) (F : A3.Weight) (i j : ℕ) :
    A3.eval 0 b (43-b) a F i j =
      ∑ t ∈ Finset.range (deg a+1), (coeff b a t : ℤ) * F i (j+(deg a-t)) := by
  rcases hb with rfl|rfl
  · rw [eval_one 42 a F i j (deg a) le_rfl]
    simp only [coeff, beq_self_eq_true,ite_true,single_eq]
  · rw [eval_two 41 a F i j,triangle_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [coeff,show (2 == 1) = false by decide, Bool.false_eq_true,ite_false]
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum,Finset.sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_range] at hu
    rw [double_eq,show u+(t-u) = t by omega]

lemma no_zeros (l : B2.Series) (G : ℕ → ℤ) :
    (((l.filter (fun z => z.2 != 0)).map (fun z => z.2 * G z.1))).sum =
      (l.map (fun z => z.2 * G z.1)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x.2 = 0 <;> simp [h,ih]

theorem packet_spec (b : ℕ) (hb : b = 1 ∨ b = 2) (μ : List ℕ)
    (F : A3.Weight) (i j : ℕ) :
    A3.eval 0 b (43-b) μ F i j =
      ((packet b μ).map (fun p => p.2 * F i (j+p.1))).sum := by
  rw [whole b hb,packet,no_zeros _ (fun x => F i (j+x)),List.map_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,A3.degree_same]
  symm
  refine Finset.sum_subset (range_mono (Nat.succ_le_succ (min_le_left _ _))) ?_
  intro t ht hn
  simp only [limit,mem_range] at ht hn
  simp only [Function.comp_apply]
  rw [coeff_zero b hb μ t (by omega)]
  simp

theorem small_spec (b : ℕ) (c : List ℕ) (F : ℕ → ℕ → ℤ) (u : ℕ)
    (hb : b = 1 ∨ b = 2) :
    A3.eval 0 b (43-b) c F u 0 = ((small b c).map fun x => x.2 * F u x.1).sum := by
  simpa only [small,Nat.zero_add] using packet_spec b hb c F u 0

end Bgp212.J2
end

section
noncomputable section
namespace Bgp212.J2
open MonoSym Finset

def pweight (B r : ℕ) :=
  ∑ x ∈ Finset.range (r+1), r.descFactorial x * 82^(r-x) * B^x

def power (m B : ℕ) : ℕ → List ℕ → ℕ
  | 0,a => nmon a m * B2.shapeFac a * B^(deg a)
  | b+1,a => ∑ r ∈ choices a, pweight B r * power m B b (dropExp a r)

lemma eval_power (m B b : ℕ) (a : List ℕ) (j : ℕ) :
    A3.eval 0 b m a (fun _ y => (B : ℤ)^y) 0 j =
    (power m B b a : ℤ) * (B : ℤ)^j := by
  induction b generalizing a j with
  | zero =>
    rw [power,A3.eval_zero,Nat.cast_mul _ (B^(deg a)),Nat.cast_pow,pow_add]
    ring
  | succ b ih =>
    have unroll : A3.eval 0 (b+1) m a (fun _ y => (B : ℤ)^y) 0 j =
        ∑ r ∈ choices a, ∑ i ∈ Finset.range (r+1), C3.stepWeight 82 r i *
          A3.eval 0 b m (dropExp a r) (fun _ y => (B : ℤ)^y) 0 (j+i) := by
      rw [A3.eval_succ_right,choices,sum_insert (by simp),sum_image Nat.succ_injective.injOn]
      simp [dropExp,C3.stepWeight]
    rw [unroll,power,Nat.cast_sum,sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [pweight,Nat.cast_mul,Nat.cast_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← A3.transWeight_spec,A3.transWeight,ih,pow_add,Nat.cast_mul _ (B^i),Nat.cast_pow]
    ring

lemma line_scale (h B r : ℕ) (hr : r ≤ h) :
    h.factorial * B^h * pweight B r = r.factorial * B^r * line h B r := by
  rw [pweight,← sum_range_reflect,line,← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range,mul_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  have htr : t ≤ r := by omega
  have hth := htr.trans hr
  have hfac := Nat.factorial_mul_descFactorial (show r-t ≤ r by omega)
  rw [show r-(r-t) = t by omega] at hfac
  have hf : h.factorial * r.descFactorial (r-t) = r.factorial * (h.factorial/t.factorial) := by
    calc
      _ = (h.factorial/t.factorial)*t.factorial * r.descFactorial (r-t) := by
        rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial hth)]
      _ = _ := by rw [mul_assoc,hfac,mul_comm]
  have hp : B^h * B^(r-t) = B^r * B^(h-t) := by
    rw [← pow_add,← pow_add,show h+(r-t) = r+(h-t) by omega]
  simp only [Nat.add_sub_cancel,show r-(r-t) = t by omega]
  calc
    _ = h.factorial * r.descFactorial (r-t) * (B^h * B^(r-t)) * 82^t := by ring
    _ = _ := by rw [hf,hp]; ring

lemma height_le (a : List ℕ) (h : ℕ) :
    height a ≤ h ↔ ∀ e ∈ a, e+1 ≤ h := by
  induction a with
  | nil => simp [height]
  | cons e l ih => simp [height,ih]

lemma step_sizes {a : List ℕ} {h r : ℕ} (ha : height a ≤ h) (hr : r ∈ choices a) :
    r ≤ h ∧ height (dropExp a r) ≤ h := by
  cases r with
  | zero => exact ⟨Nat.zero_le _,ha⟩
  | succ e =>
    have he : e ∈ a := by simpa [choices] using hr
    rw [dropExp,height_le]
    rw [height_le] at ha
    exact ⟨ha _ he,fun d hd => ha d (List.mem_of_mem_erase hd)⟩

lemma power_scale (m B b : ℕ) (a : List ℕ) (h : ℕ) (ha : height a ≤ h) :
    (h.factorial * B^h)^b * power m B b a =
      B2.shapeFac a * B^(deg a) * mark m (line h B) b a := by
  induction b generalizing a with
  | zero => rw [power,mark]; ring
  | succ b ih =>
    rw [power,mark,mul_sum,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨hrh,hd⟩ := step_sizes ha hr
    calc
      _ = (h.factorial * B^h * pweight B r) *
            ((h.factorial * B^h)^b * power m B b (dropExp a r)) := by ring
      _ = (r.factorial * B^r * line h B r) *
            (B2.shapeFac (dropExp a r) * B^(deg (dropExp a r)) * mark m (line h B) b (dropExp a r)) := by
              rw [ih _ hd,line_scale _ _ _ hrh]
      _ = (r.factorial * B2.shapeFac (dropExp a r)) * B^(r + deg (dropExp a r)) *
          (line h B r * mark m (line h B) b (dropExp a r)) := by rw [pow_add]; ring
      _ = _ := by rw [fac_drop hr,← degree_step hr]
end Bgp212.J2
end
end

section
noncomputable section
namespace Bgp212.J2
open MonoSym Finset

lemma rect_ok (b : ℕ) (hb : b = 1 ∨ b = 2) (a : List ℕ) (f : ℕ → ℕ) :
    (if b == 1 then 43 else 1806) * mark (43-b) f b a =
      nmon a 43 * rect b a f := by
  rcases hb with rfl|rfl
  · exact mark_one 42 a f
  · exact mark_two 41 a f

lemma scaled (b : ℕ) (hb : b = 1 ∨ b = 2) (a : List ℕ) (B : ℕ) :
    (if b == 1 then 43*(height a).factorial else 1806*(height a).factorial*(height a).factorial) *
      power (43-b) B b a * B^(b*height a) =
    A3.baseMass 43 a * rect b a (line (height a) B) * B^(B2.deg a) := by
  let h := height a
  let l := line h B
  let s := if b == 1 then 43 else 1806
  have hs : (if b == 1 then 43*h.factorial else 1806*h.factorial*h.factorial) =
      s * h.factorial^b := by
    unfold s
    rcases hb with rfl|rfl <;> simp [pow_two,mul_assoc]
  rw [hs,A3.baseMass_spec,← A3.degree_same]
  calc
    _ = s * ((h.factorial*B^h)^b * power (43-b) B b a) := by
      rw [Nat.mul_comm b (height a),pow_mul,mul_pow]
      dsimp [h]
      ring
    _ = s * (B2.shapeFac a * B^(deg a) * mark (43-b) l b a) := by
      rw [power_scale _ _ _ _ h le_rfl]
    _ = (s * mark (43-b) l b a) * B2.shapeFac a * B^(deg a) := by ring
    _ = _ := by
      unfold s l h
      rw [rect_ok b hb]
      ring

lemma cancel_degree (B x y e d : ℕ) (hp : 0 < B) (h : x * B^e = y * B^d) :
    x * B^(e-d) = y * B^(d-e) := by
  rcases le_total e d with hed|hde
  · rw [Nat.sub_eq_zero_of_le hed,pow_zero,mul_one]
    apply Nat.mul_right_cancel (Nat.pow_pos (n:=e) hp)
    rw [mul_assoc,Nat.pow_sub_mul_pow B hed,h]
  · rw [Nat.sub_eq_zero_of_le hde,pow_zero,mul_one]
    apply Nat.mul_right_cancel (Nat.pow_pos (n:=d) hp)
    rw [mul_assoc,Nat.pow_sub_mul_pow B hde,h]

lemma direct_eq (b : ℕ) (a : List ℕ) (B : ℕ) (hb : b = 1 ∨ b = 2) (hp : 0 < B) :
    direct b a B = power (43-b) B b a := by
  unfold direct
  dsimp only
  apply Nat.div_eq_of_eq_mul_right
  · split <;> positivity
  · rw [mul_right_comm _ _ (power _ _ _ _)]
    exact (cancel_degree B _ _ _ _ hp (scaled b hb a B)).symm

theorem direct_eval (b : ℕ) (a : List ℕ) (B : ℕ) (hb : b = 1 ∨ b = 2) (hp : 0 < B) :
    B2.evalZ (B : ℤ) (small b a) = (direct b a B : ℤ) := by
  rw [direct_eq b a B hb hp]
  have he := small_spec b a (fun _ y => (B : ℤ)^y) 0 hb
  rw [eval_power,pow_zero,mul_one] at he
  exact he.symm

lemma mass_eval_one (b : ℕ) (a : List ℕ) :
    (B2.massP (small b a) : ℤ) = B2.evalZ 1 (small b a) := by
  rw [B2.massP,B2.evalZ,Nat.cast_list_sum,List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
  simp

theorem direct_mass (b : ℕ) (a : List ℕ) (hb : b = 1 ∨ b = 2) :
    B2.massP (small b a) = direct b a 1 := by
  apply Int.natCast_inj.mp
  rw [mass_eval_one]
  exact direct_eval b a 1 hb (by decide)

end Bgp212.J2
end
end

section
noncomputable section
namespace Bgp212.C3
open B2 (Row Series)
open MonoSym (dropExp choices)
open SquareH
open Bgp212Simplex (rowsZ seriesZ)

abbrev SmallFn := ℕ → List ℕ → Series

def smallValid (S : SmallFn) (b : ℕ) : Prop :=
  ∀ (c : List ℕ) (F : A3.Weight) (u : ℕ), A3.eval 0 b (43-b) c F u 0 =
    ((S b c).map fun x => x.2 * F u x.1).sum

def smallBound (S : SmallFn) (b : ℕ) : Prop :=
  ∀ c, ∀ x ∈ S b c, x.1 ≤ B2.deg c

def firstSlice (b r e j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (r+1), stepWeight 82 r i * lowerKernel 1 b e i j

def onePrice (S : SmallFn) (b r : ℕ) (c : List ℕ) (e : ℕ) : ℤ :=
  ((S b (dropExp c r)).map fun x => x.2 * firstSlice b r e x.1).sum

def active (r : ℕ) (c : List ℕ) : Prop := r = 0 ∨ r-1 ∈ c
instance (r : ℕ) (c : List ℕ) : Decidable (active r c) := by unfold active; infer_instance

lemma active_iff (r : ℕ) (c : List ℕ) : active r c ↔ r ∈ choices c := by
  cases r <;> simp [active,choices]

lemma drop_degree {r : ℕ} {c : List ℕ} (h : active r c) :
    B2.deg c = r + B2.deg (dropExp c r) := by
  cases r with
  | zero => simp [dropExp]
  | succ r =>
    have hr : r ∈ c := by simpa [active] using h
    rw [← A3.degree_same,← A3.degree_same,dropExp,deg_erase hr]

lemma onePrice_eq {S : SmallFn} {b : ℕ} (hs : smallValid S b) (r : ℕ) (c : List ℕ) (e : ℕ) :
    onePrice S b r c e = ∑ i ∈ Finset.range (r+1), stepWeight 82 r i *
      A3.eval 0 b (43-b) (dropExp c r) (lowerKernel 1 b e) i 0 := by
  unfold smallValid at hs
  simp only [onePrice,firstSlice,hs,Finset.mul_sum,← List.sum_map_mul_left]
  rw [B2.list_finset]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro x _
  ring

theorem rowPrice_split {S : SmallFn} {b : ℕ} (hs : smallValid S b) (c : List ℕ) (e : ℕ) :
    rowPrice b c e = ∑ r ∈ choices c, onePrice S b r c e := by
  rw [rowPrice,A3.eval_succ_left,choices,Finset.sum_insert (by simp),
    Finset.sum_image Nat.succ_injective.injOn]
  simp only [onePrice_eq hs,dropExp,Nat.zero_add]
  simp [stepWeight]

lemma even_choices {c : List ℕ} (hc : deg c ≤ 40 ∧ ∀ x ∈ c, Even (x+1)) :
    choices c = ((Finset.range 21).image fun i => 2*i).filter (fun r => active r c) := by
  symm
  apply Finset.ext
  intro r
  rw [Finset.mem_filter,← active_iff]
  refine ⟨And.right,fun hr => ⟨?_,hr⟩⟩
  have hd := drop_degree hr
  rw [← A3.degree_same] at hd
  have he : Even r := by
    cases r with
    | zero => exact ⟨0,rfl⟩
    | succ k => exact hc.2 k (by simpa [active] using hr)
  obtain ⟨i,hi⟩ := he
  have := hc.1
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),by omega⟩

def piece (S : SmallFn) (b r : ℕ) (rs : List Row) : ℤ :=
  (rs.map fun x => if active r x.1 then seriesZ (onePrice S b r x.1) x.2 else 0).sum

theorem row_decomp {S : SmallFn} {b : ℕ} (hb : b ≤ 2) (hs : smallValid S b) :
    rowZ 1 b = ∑ i ∈ Finset.range 21, piece S b (2*i) rows := by
  rw [rowZ, compact_row b hb rows square_eval,rowsZ]
  simp only [piece, ← B2.list_finset]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro r hr
  have he := even_choices (UV.rows_bounds r hr)
  have hi : Function.Injective (fun i : ℕ => 2*i) := by intro x y h; dsimp only at h; omega
  simp only [seriesZ,rowPrice_split hs,Finset.mul_sum]
  rw [B2.list_finset,he,Finset.sum_filter,Finset.sum_image hi.injOn]

end Bgp212.C3
end
end

section
noncomputable section
namespace Bgp212.C3
open B2 (Row Series conv evalZ massP sum_pairs)
open Bgp212.UV (stretch lookup_slab blockAt trace slab extract encodedSlab dense slabMass)
open MonoSym (dropExp)
open Bgp212Simplex (seriesZ)

def products (S : SmallFn) (b r : ℕ) (x : Row) : Series :=
  if active r x.1 then conv (stretch (44-r) x.2) (S b (dropExp x.1 r)) else []

def productSum (S : SmallFn) (b r : ℕ) (rs : List Row) :=
  rs.flatMap (products S b r)

def packed (S : SmallFn) (b r : ℕ) (rs : List Row) : ℤ :=
  (rs.map fun x => if active r x.1 then
    blockAt UV.rad (44-r) x.2 * evalZ UV.rad (S b (dropExp x.1 r)) else 0).sum

def bound (S : SmallFn) (b r : ℕ) (rs : List Row) : ℕ :=
  (rs.map fun x => if active r x.1 then
    massP x.2 * massP (S b (dropExp x.1 r)) else 0).sum

lemma productSum_eval (S : SmallFn) (b r : ℕ) (rs : List Row) :
    evalZ UV.rad (productSum S b r rs) = packed S b r rs := by
  rw [productSum,evalZ,sum_pairs,packed]
  apply congrArg List.sum
  refine List.map_congr_left fun x _ => ?_
  change evalZ UV.rad (products S b r x) = _
  rw [products]
  split
  · rw [B2.eval_conv,UV.eval_stretch]
  · rfl

lemma productSum_bound (S : SmallFn) (b r : ℕ) (rs : List Row) :
    massP (productSum S b r rs) = bound S b r rs := by
  rw [productSum,B2.mass_flat,bound]
  apply congrArg List.sum
  refine List.map_congr_left fun x _ => ?_
  rw [products]
  split
  · rw [B2.mass_conv,UV.mass_stretch]
  · rfl

lemma productSum_trace {S : SmallFn} {b : ℕ} (hs : smallBound S b) (r : ℕ)
    (rs : List Row) (hr : validRows rs) (K : UV.Slice)
    (hk : ∀ e j, e+j+r ≤ 44 → K e j = firstSlice b r e j) :
    trace (44-r) K (productSum S b r rs) = piece S b r rs := by
  rw [productSum,UV.trace_flat,piece]
  apply congrArg List.sum
  refine List.map_congr_left fun x hx => ?_
  rw [products]
  split
  next h =>
    rw [trace,UV.atDigit_conv,conv,sum_pairs,stretch,List.map_map,seriesZ]
    apply congrArg List.sum
    refine List.map_congr_left fun z hz => ?_
    simp only [Function.comp_def,List.map_map,onePrice]
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    refine List.map_congr_left fun y hy => ?_
    have hm := hs _ y hy
    have hd := drop_degree h
    have he := hr x hx z hz
    change z.2*y.2*UV.lookup (UV.topDigit (44-r)) (UV.index (44-r) z.1 y.1)
      (slab (44-r) K) = _
    rw [lookup_slab _ _ _ _ (by omega),hk _ _ (by omega),mul_assoc]
  next => rfl

def passed (b r : ℕ) (rs : List Row) (K : UV.Slice) (v : ℤ) : Prop :=
  2 * (bound J2.small b r rs * slabMass (44-r) K) < UV.rad ∧
  extract UV.rad (44-r) (packed J2.small b r rs * dense UV.rad (44-r) K) = v
instance (b r : ℕ) (rs : List Row) (K : UV.Slice) (v : ℤ) :
    Decidable (passed b r rs K v) := by unfold passed; infer_instance

theorem passed_ok {b r : ℕ} (hb : b = 1 ∨ b = 2)
    {rs : List Row} (hr : validRows rs) {K : UV.Slice}
    (hk : ∀ e j, e+j+r ≤ 44 → K e j = firstSlice b r e j)
    {v : ℤ} (hp : passed b r rs K v) : piece J2.small b r rs = v := by
  have h := hp.1
  rw [← productSum_bound,UV.slabMass_spec] at h
  have he : dense UV.rad (44-r) K = evalZ UV.rad (slab (44-r) K) := by
    rw [UV.dense_spec]
    simp only [encodedSlab,evalZ,Nat.cast_pow]
  have hv := hp.2
  rw [← productSum_eval,he,UV.extract_spec _ _ _ _ h,productSum_trace
    (fun c => J2.small_bound b c hb) r rs hr K hk] at hv
  exact hv

end Bgp212.C3
end
end

section
namespace Bgp212.P3
open Bgp212.UV

theorem first_eq (b r e j : ℕ) (hb : b = 1 ∨ b = 2) (h : e+j+r ≤ 44) :
    firstSlice b r e j = C3.firstSlice b r e j := firstSlice_spec b r e j hb h

theorem first_slab (b r : ℕ) (hb : b = 1 ∨ b = 2) (hr : r ≤ 44) :
    slab (44-r) (firstSlice b r) = slab (44-r) (C3.firstSlice b r) := by
  unfold slab
  refine List.flatMap_congr fun e he => ?_
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp he
  have := List.mem_range.mp hj
  rw [first_eq b r e j hb (by omega)]

def firstPack (b r : ℕ) : ℤ := dense rad (44-r) (firstSlice b r)
def firstMass (b r : ℕ) : ℕ := slabMass (44-r) (firstSlice b r)

theorem firstPack_spec (b r : ℕ) (hb : b = 1 ∨ b = 2) (hr : r ≤ 44) :
    firstPack b r = encodedSlab rad (44-r) (C3.firstSlice b r) := by
  rw [firstPack,dense_spec,encodedSlab,encodedSlab,first_slab b r hb hr]

theorem firstMass_spec (b r : ℕ) (hb : b = 1 ∨ b = 2) (hr : r ≤ 44) :
    firstMass b r = B2.massP (slab (44-r) (C3.firstSlice b r)) := by
  rw [firstMass,slabMass_spec,first_slab b r hb hr]



end Bgp212.P3
end

section
namespace Bgp212.P3
open Bgp212.UV

/- Canonical arguments let the kernel share the radial polynomial for all
i,j on a diagonal within a single checked expression. -/
def canonical (t : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range 45).map f).getD t 0

lemma canonical_eq (t : ℕ) (f : ℕ → ℤ) (ht : t ≤ 44) :
    canonical t f = f t := by
  have h : t < ((List.range 45).map f).length := by simp; omega
  rw [canonical,List.getD,List.getElem?_eq_getElem h]
  simp

def sharedK (b e i j : ℕ) : ℤ :=
  canonical (i+j) (fun t => atDegree 1 b e t i)
def sharedDot (b r e j : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => sharedDot b r e j i + A3.transWeight r i * sharedK b e i j
def sharedSlice (b r e j : ℕ) : ℤ := sharedDot b r e j (r+1)

lemma sharedDot_eq (b r e j u : ℕ) (h : j+u ≤ 45) :
    sharedDot b r e j u = dot b r e j u := by
  induction u with
  | zero => rfl
  | succ i ih =>
    rw [sharedDot,dot,ih (by omega),sharedK,canonical_eq _ _ (by omega)]

lemma shared_eq (b r e j : ℕ) (h : e+j+r ≤ 44) :
    sharedSlice b r e j = firstSlice b r e j :=
  sharedDot_eq _ _ _ _ _ (by omega)

def sharedPack (b r : ℕ) : ℤ := dense rad (44-r) (sharedSlice b r)
def sharedMass (b r : ℕ) : ℕ := slabMass (44-r) (sharedSlice b r)

lemma shared_slab (b r : ℕ) (hr : r ≤ 44) :
    slab (44-r) (sharedSlice b r) = slab (44-r) (firstSlice b r) := by
  unfold slab
  refine List.flatMap_congr fun e he => ?_
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp he
  have := List.mem_range.mp hj
  rw [shared_eq b r e j (by omega)]

theorem sharedPack_spec (b r : ℕ) (hb : b = 1 ∨ b = 2) (hr : r ≤ 44) :
    sharedPack b r = encodedSlab rad (44-r) (C3.firstSlice b r) := by
  rw [sharedPack,dense_spec,encodedSlab,encodedSlab,shared_slab b r hr,first_slab b r hb hr]

theorem sharedMass_spec (b r : ℕ) (hb : b = 1 ∨ b = 2) (hr : r ≤ 44) :
    sharedMass b r = B2.massP (slab (44-r) (C3.firstSlice b r)) := by
  rw [sharedMass,slabMass_spec,shared_slab b r hr,first_slab b r hb hr]


end Bgp212.P3
end

section
/-! At r=0 the i-sum has one term. Three of the four level-zero
tables collapse to a vector, and only the right kernel needs a triangle. -/
namespace Bgp212.P3.Origin
open Bgp212.UV

abbrev Data := ℕ × ℕ × ℕ × List ℕ
def readN (z k : ℕ) : ℤ := Int.ofNat ((z >>> (928*k)) % 2^928)
def rentry (D : Data) (j i : ℕ) : ℤ := readN (D.2.2.2.getD j 0) i

def validate (D : Data) (b j : ℕ) : Bool :=
  (readN D.1 j == zero80 1 b 0 j) &&
  (-readN D.2.1 j == zeroLeft 1 b 0 j) &&
  (readN D.2.2.1 j == zeroCorrection 1 b 0 j) &&
  below (fun i => rentry D j i == zeroRight 1 b i j) (45-j)

def value80 (D : Data) (j k : ℕ) : ℤ := readN D.1 (j+k)
def value82 (D : Data) (j k : ℕ) : ℤ :=
  -readN D.2.1 (j+k) + (k:ℤ)*readN D.2.2.1 (j+k) + rentry D j k

def conv (f : ℕ → ℤ) (d : ℕ) : ℕ → ℕ → ℤ
  | 0,k => f k
  | e+1,k => ((d^(e+1) : ℕ) : ℤ) * f k + ((e+1:ℕ):ℤ) * conv f d e (k+1)

theorem conv_zero (f : ℕ → ℤ) (d e : ℕ) :
    conv f d e 0 = ∑ k ∈ Finset.range (e+1), weight d e k * f k := by
  have h (k m : ℕ) : conv f d (m+1) k =
      (d:ℤ)^(m+1) * conv f d 0 k + ((m:ℤ)+1) * conv f d m (k+1) := by
    rw [conv,conv,Int.natCast_pow,Int.natCast_add,Int.natCast_one]
  simpa only [Nat.zero_add,conv] using
    (expand d (fun k e => conv f d e k) h 0 e)

def slice (D : Data) (e j : ℕ) : ℤ :=
  conv (value80 D j) 80 e 0 + 2 * conv (value82 D j) 82 e 0

theorem slice_eq {D : Data} {b : ℕ} (hv : ∀ j < 45, validate D b j = true)
    (hb : b = 1 ∨ b = 2) (e j : ℕ) (h : e+j ≤ 44) :
    slice D e j = C3.firstSlice b 0 e j := by
  have hfirst : C3.firstSlice b 0 e j = C3.lowerKernel 1 b e 0 j := by
    simp [C3.firstSlice,C3.stepWeight]
  rw [hfirst,lower_zero _ _ _ _ _ (by decide) (by decide) (by omega) (by omega),
    slice,conv_zero,conv_zero,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have ht := Finset.mem_range.mp hk
  have hx := hv (j+k) (by omega)
  have hy := hv j (by omega)
  simp only [validate,Bool.and_eq_true,beq_iff_eq] at hx hy
  have hz := eq_of_beq (below_ok hy.2 (show k < 45-j by omega))
  simp only [value80,value82,weightedZero,show 1 < (8:ℕ) from by decide,ite_true,
    Nat.zero_add,hx.1.1.1,hx.1.1.2,hx.1.2,hz]
  norm_num

def pack (D : Data) : ℤ := dense rad 44 (slice D)
def mass (D : Data) : ℕ := slabMass 44 (slice D)

lemma slab_eq {D : Data} {b : ℕ} (hv : ∀ j < 45, validate D b j = true)
    (hb : b = 1 ∨ b = 2) :
    slab 44 (slice D) = slab 44 (C3.firstSlice b 0) := by
  unfold slab
  refine List.flatMap_congr fun e he => ?_
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp he
  have := List.mem_range.mp hj
  rw [slice_eq hv hb e j (by omega)]

theorem pack_eq {D : Data} {b : ℕ} (hv : ∀ j < 45, validate D b j = true)
    (hb : b = 1 ∨ b = 2) :
    pack D = encodedSlab rad 44 (C3.firstSlice b 0) := by
  rw [pack,dense_spec,encodedSlab,encodedSlab,slab_eq hv hb]

theorem mass_eq {D : Data} {b : ℕ} (hv : ∀ j < 45, validate D b j = true)
    (hb : b = 1 ∨ b = 2) :
    mass D = B2.massP (slab 44 (C3.firstSlice b 0)) := by
  rw [mass,slabMass_spec,slab_eq hv hb]




end Bgp212.P3.Origin
end

section
noncomputable section
namespace Bgp212.C3
open B2 (Row)
open SquareH (rows)

theorem row_univariate (b : ℕ) (hb : b = 1 ∨ b = 2) :
    rowZ 1 b = ∑ i ∈ Finset.range 21, piece J2.small b (2*i) rows :=
  row_decomp (by omega) (fun c F u => J2.small_spec b c F u hb)

def checks (b r : ℕ) (rs : List Row) (z : ℤ) :=
  passed b r rs (P3.sharedSlice b r) z
instance (b r : ℕ) (rs : List Row) (z : ℤ) : Decidable (checks b r rs z) := by
  unfold checks; infer_instance

lemma shared_price (b r e j : ℕ) (hb : b = 1 ∨ b = 2) (h : e+j+r ≤ 44) :
    P3.sharedSlice b r e j = firstSlice b r e j :=
  (P3.shared_eq _ _ _ _ h).trans (P3.first_eq _ _ _ _ hb h)

theorem checks_ok {b r : ℕ} {rs : List Row} {z : ℤ} (hb : b=1 ∨ b=2)
    (hr : validRows rs) (h : checks b r rs z) :
    piece J2.small b r rs = z :=
  passed_ok hb hr (fun e j => shared_price b r e j hb) h

theorem checked_components {b : ℕ} (hb : b = 1 ∨ b = 2) (z : ℕ → ℤ)
    (h : ∀ i ∈ Finset.range 21, piece J2.small b (2*i) rows = z i)
    (hs : (∑ i ∈ Finset.range 21, z i) = targetZ 1 b) :
    rowZ 1 b = targetZ 1 b := (row_univariate b hb).trans ((Finset.sum_congr rfl h).trans hs)

theorem piece_chunks (S : SmallFn) (b r : ℕ) (rs : List (List Row)) :
    piece S b r rs.flatten = (rs.map (piece S b r)).sum := by
  simp only [piece,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
  rfl

lemma checked_chunks {b r : ℕ} (hb : b = 1 ∨ b = 2) (xs : List (List Row × ℤ))
    (hl : (xs.map Prod.fst).flatten = rows) (h : ∀ v ∈ xs, checks b r v.1 v.2) :
    piece J2.small b r rows = (xs.map Prod.snd).sum := by
  rw [← hl,piece_chunks,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun v hv =>
    checks_ok hb (fun x hx => valid_squareRows x
      (by rw [← hl]; exact List.mem_flatten.mpr ⟨v.1,List.mem_map_of_mem hv,hx⟩)) (h v hv))

end Bgp212.C3
end
end

section
namespace Bgp212.C3
open B2 (Row massP)
open MonoSym (dropExp)
open Bgp212.UV (blockAt extract)

def directSum (b r : ℕ) (rs : List Row) : ℤ :=
  (rs.map fun x => if active r x.1 then
    blockAt UV.rad (44-r) x.2 * (J2.direct b (dropExp x.1 r) UV.rad : ℤ) else 0).sum

def directNorm (b r : ℕ) (rs : List Row) : ℕ :=
  (rs.map fun x => if active r x.1 then
    massP x.2 * J2.direct b (dropExp x.1 r) 1 else 0).sum

def directOK (b r : ℕ) (rs : List Row) (v : ℤ) : Prop :=
  2 * (directNorm b r rs * P3.sharedMass b r) < UV.rad ∧
    extract UV.rad (44-r) (directSum b r rs * P3.sharedPack b r) = v
instance (b r : ℕ) (rs : List Row) (v : ℤ) : Decidable (directOK b r rs v) := by
  unfold directOK; infer_instance
end Bgp212.C3
end
