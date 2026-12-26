import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Square
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.TableProof
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC1B0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC1B1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC1B2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC1B3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC2B0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC2B1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC2B2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC2B3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC3B0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC3B1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC3B2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC3B3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC4B0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC4B1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC4B2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC4B3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC5B0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC5B1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC5B2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC5B3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC6B0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC6B1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC6B2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC6B3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC7B0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC7B1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC7B2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC7B3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC8B0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC8B1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC8B2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.XC8B3

section
noncomputable section
namespace Bgp212.UV.YFold

lemma rep_cons (e : ℕ) (a : List ℕ) :
    repeats (e::a) = (a.count e + 1) * repeats a := by
  have hold : repeats a = (a.count e).factorial *
      ∏ j ∈ a.toFinset.erase e, (a.count j).factorial := by
    by_cases he : e ∈ a.toFinset
    · exact (Finset.mul_prod_erase _ (fun j => (a.count j).factorial) he).symm
    · have h0 : a.count e = 0 := List.count_eq_zero.mpr (by simpa using he)
      simp [repeats,Finset.erase_eq_of_notMem he,h0]
  rw [hold,repeats,List.toFinset_cons,
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self e a.toFinset),
    Finset.erase_insert_eq_erase,List.count_cons_self,Nat.factorial_succ,mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl ?_))
  intro j hj
  have h := (Finset.mem_erase.mp hj).1
  simp [Ne.symm h]

lemma mark_count (e : ℕ) (a : List ℕ) (s : ℕ) :
    (a.count e + 1) * nmon (e::a) s = s * nmon a (s-1) := by
  cases s with
  | zero => simp [nmon]
  | succ s =>
    rw [Nat.succ_sub_one]
    by_cases h : a.length ≤ s
    · have p : 0 < repeats a := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
      have h₁ := nmon_exact (e::a) (s+1) (by simp [h])
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub,rep_cons,Nat.factorial_succ] at h₁
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (s-a.length)) p)
      rw [mul_assoc (s+1),nmon_exact _ _ h,← h₁]
      ring
    · simp [nmon,h]

def fill (w : ℕ → ℕ) (s : ℕ) (a : Bag) :=
  nmon a.toList s * (a.toList.map w).prod

lemma fill_list (w : ℕ → ℕ) (s : ℕ) (a : List ℕ) :
    fill w s (a : Bag) = nmon a s * (a.map w).prod := by
  have h : (a : Bag).toList.Perm a := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  rw [fill,nmon_perm h,(h.map w).prod_eq]

lemma marked (w : ℕ → ℕ) (s e : ℕ) (a : Bag) :
    (e ::ₘ a).count e * fill w s (e ::ₘ a) = s * w e * fill w (s-1) a := by
  have h : (e ::ₘ a).toList.Perm (e::a.toList) := by
    rw [← Multiset.coe_eq_coe,Multiset.coe_toList,← Multiset.cons_coe,Multiset.coe_toList]
  have hc : (e ::ₘ a).count e = a.toList.count e + 1 := by
    rw [← Multiset.coe_count,Multiset.coe_toList,Multiset.count_cons]
    simp
  rw [fill,fill,hc,nmon_perm h,(h.map w).prod_eq,List.map_cons,List.prod_cons,
    ← mul_assoc,mark_count]
  ring

def total (f g : Bag → ℕ) (a : Bag) := ∑ p ∈ diag a, f p.1 * g p.2

lemma total_swap (f g : Bag → ℕ) (a : Bag) : total f g a = total g f a := by
  unfold total
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_
    (fun p _ => rfl) (fun p _ => rfl) (fun p _ => mul_comm ..) <;>
    intro p hp <;> rw [mem_diag] <;> exact (add_comm p.2 p.1).trans (mem_diag.mp hp)

lemma lift_left (e : ℕ) (a : Bag) (f g : Bag → ℕ) :
    total (fun b => b.count e * f b) g (e ::ₘ a) =
    ∑ p ∈ diag a, (e ::ₘ p.1).count e * f (e ::ₘ p.1) * g p.2 := by
  unfold total
  let G (p : Pair) := p.1.count e * f p.1 * g p.2
  have ht : (∑ p ∈ diag (e ::ₘ a), G p) =
      ∑ p ∈ (diag (e ::ₘ a)).filter (e ∈ ·.1), G p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro p hp hno
    have he : e ∉ p.1 := fun h => hno (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp only [G,Multiset.count_eq_zero.mpr he,zero_mul]
  change (∑ p ∈ diag (e ::ₘ a), G p) = _
  rw [ht]
  symm
  refine Finset.sum_nbij' (put e) (rem e) ?_ ?_
    (fun p _ => rem_put _ _) (fun p hp => put_rem (Finset.mem_filter.mp hp).2)
    (fun p _ => rfl)
  · intro p hp
    refine Finset.mem_filter.mpr ⟨mem_diag.mpr ?_,by simp [put]⟩
    change (e ::ₘ p.1)+p.2 = _
    rw [Multiset.cons_add,mem_diag.mp hp]
  · intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hp
    apply mem_diag.mpr
    change p.1.erase e + p.2 = _
    apply (Multiset.cons_inj_right e).mp
    rw [← Multiset.cons_add,Multiset.cons_erase h',mem_diag.mp h]

lemma total_left (w : ℕ → ℕ) (s e : ℕ) (a : Bag) (g : Bag → ℕ) :
    total (fun b => b.count e * fill w s b) g (e ::ₘ a) =
    s * w e * total (fill w (s-1)) g a := by
  rw [lift_left,total,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [marked,mul_assoc (s*w e)]

lemma total_step (w v : ℕ → ℕ) (s t e : ℕ) (a : Bag) :
    (a.count e + 1) * total (fill w s) (fill v t) (e ::ₘ a) =
    s*w e*total (fill w (s-1)) (fill v t) a +
    t*v e*total (fill w s) (fill v (t-1)) a := by
  nth_rw 1 [total_swap (fill w s) (fill v (t-1)) a]
  rw [← total_left, ← total_left, total_swap (fun b => b.count e * fill v t b)]
  unfold total
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hc : p.1.count e + p.2.count e = a.count e + 1 := by
    rw [← Multiset.count_add,mem_diag.mp hp,Multiset.count_cons]
    simp
  rw [← hc]
  ring


end Bgp212.UV.YFold
end
end

section
namespace Bgp212.UV.XC
open B2 (Series Row evalZ massP sum_pairs conv scaleP)
def translated (j : ℕ) (p : Series) : Series :=
  p.map (fun a => (index 44 j a.1,a.2))

def rowY (s : ℕ) (a : List ℕ) : Series :=
  (splits a).flatMap fun p =>
    scaleP (amt s p) (translated (deg p.2) (packet p.1))
def y (s : ℕ) (a : List ℕ) : ℕ :=
  ((splits a).map (fun p =>
    (multiple Z s p) <<< (1632 * (45 * deg p.2)))).sum
def yMass (s : ℕ) (a : List ℕ) : ℕ :=
  ((splits a).map (multiple 1 s)).sum

lemma eval_translated (j : ℕ) (p : Series) :
    evalZ Z (translated j p) = (Z:ℤ)^(45*j) * evalZ Z p := by
  simp only [evalZ,translated,List.map_map,Function.comp_def,index,← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left (fun u _ => ?_)
  rw [pow_add,mul_left_comm]
lemma mass_translated (j : ℕ) (p : Series) :
    massP (translated j p) = massP p := by
  simp only [translated,massP,List.map_map,Function.comp_def]
lemma cast_sum_map {α : Type} (l : List α) (f : α → ℕ) :
    ((l.map f).sum : ℤ) = (l.map (fun x => (f x:ℤ))).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons,List.sum_cons,Nat.cast_add,ih,List.map_cons,List.sum_cons]
lemma eval_y (s : ℕ) (a : List ℕ) :
    evalZ Z (rowY s a) = (y s a : ℤ) := by
  rw [rowY,evalZ,sum_pairs,y,cast_sum_map]
  apply congrArg List.sum
  refine List.map_congr_left (fun p _ => ?_)
  change evalZ Z (scaleP _ _) = _
  rw [B2.eval_scaleP,eval_translated,eval_packet,powers_fast,Nat.shiftLeft_eq,
    pow_mul (2:ℕ) 1632,multiple_spec,amt_spec,coeffN]
  rw [show ((2:ℕ)^1632) = Z from rfl]
  simp only [Nat.cast_mul,Nat.cast_pow]
  generalize ((Z:ℤ)^(45*deg p.2)) = w
  ring
lemma mass_y (s : ℕ) (a : List ℕ) : massP (rowY s a) = yMass s a := by
  simp only [rowY,B2.mass_flat,B2.mass_scaleP,mass_translated,mass_packet,powers_fast,yMass,
    amt_spec,coeffN]
  exact congrArg List.sum (List.map_congr_left (fun p _ => by rw [multiple_spec,mul_assoc]))

def basis (ch : Channel) (s : ℕ) : Slice :=
  match ch with
  | .full => fun j i => N4.alpha s i j
  | .left => fun j i => N4.beta s i j
  | .corr => fun j i => N4.corr s i j
  | .right => fun j i => N4.right s i j

def inputP (ch : Channel) (s : ℕ) (r : Row) :=
  conv (rowY s r.1) (R4.shifted (cutAt ch) (power ch) (isDeriv ch) r.2)
def sectionP (ch : Channel) (s : ℕ) (rs : List Row) := rs.flatMap (inputP ch s)
def fastRow (ch : Channel) (s : ℕ) (r : Row) : ℤ :=
  let u := y s r.1
  if u = 0 then 0 else
    R4.cod (cutAt ch) (Z^power ch) (isDeriv ch) r.2 * (u:ℤ)
def fastMass (ch : Channel) (s : ℕ) (r : Row) : ℕ :=
  R4.codMass (cutAt ch) (isDeriv ch) r.2 * yMass s r.1
def acc (ch : Channel) (s : ℕ) (rs : List Row) : ℤ :=
  (rs.map (fastRow ch s)).sum
def costAcc (ch : Channel) (s : ℕ) (rs : List Row) : ℕ :=
  (rs.map (fastMass ch s)).sum

def core (ch : Channel) (s : ℕ) (rs : List Row) :=
  trace 44 (basis ch s) (sectionP ch s rs)
def expected (s : ℕ) (rs : List Row) : ℤ :=
  core .full s rs + if s < 8 then ((s:ℤ)+1) *
    (core .left s rs + core .corr s rs + core .right s rs) else 0



end Bgp212.UV.XC
end

section
namespace Bgp212.UV.XC
open B2 (Series Row evalZ massP sum_pairs conv scaleP)

lemma eval_input (ch : Channel) (s : ℕ) (r : Row) :
    evalZ Z (inputP ch s r) = fastRow ch s r := by
  rw [inputP,B2.eval_conv,eval_y,R4.shifted_eval,fastRow]
  split
  next h => rw [h,Nat.cast_zero,zero_mul]
  next => rw [mul_comm]
lemma mass_input (ch : Channel) (s : ℕ) (r : Row) :
    massP (inputP ch s r) = fastMass ch s r := by
  rw [inputP,B2.mass_conv,mass_y,R4.shifted_mass,fastMass,mul_comm]
lemma eval_section (ch : Channel) (s : ℕ) (rs : List Row) :
    evalZ Z (sectionP ch s rs) = acc ch s rs := by
  rw [evalZ,sectionP,sum_pairs,acc]
  exact congrArg List.sum (List.map_congr_left (fun _ _ => eval_input _ _ _))
lemma mass_section (ch : Channel) (s : ℕ) (rs : List Row) :
    massP (sectionP ch s rs) = costAcc ch s rs := by
  simp only [sectionP,B2.mass_flat,mass_input,costAcc]

def test (ch : Channel) (s : ℕ) (rs : List Row) : Prop :=
  2 * (costAcc ch s rs * safeLimit s) < Z
instance (ch : Channel) (s : ℕ) (rs : List Row) : Decidable (test ch s rs) := by
  unfold test; infer_instance

theorem core_read (ch : Channel) (s : ℕ) (rs : List Row)
    (K : ℤ) (hK : K = evalZ Z (slab 44 (basis ch s)))
    (hm : massP (slab 44 (basis ch s)) ≤ safeLimit s) (h : test ch s rs) :
    core ch s rs = extract Z 44 (acc ch s rs * K) := by
  have hb : 2 * (massP (sectionP ch s rs) * massP (slab 44 (basis ch s))) < Z := by
    rw [mass_section]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hm)) h
  rw [hK,←eval_section,extract_spec Z 44 _ _ hb,core]

end Bgp212.UV.XC
end

section
noncomputable section
namespace Bgp212.UV.XC
open B2 (Series Row evalZ massP sum_pairs conv scaleP)
def node (ch : Channel) (s e i j : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (e+1),
    P3.weight (cutAt ch) e a * (if isDeriv ch then (a:ℤ) else 1) *
    (if ch = .right then basis ch s j (i+a) else basis ch s (j+a) i)

lemma term_lookup (ch : Channel) (s k u a : ℕ) (ha : k+u+a ≤ 44) :
    lookup (topDigit 44) (index 44 k u + power ch * a) (slab 44 (basis ch s)) =
      if ch = .right then basis ch s k (u+a) else basis ch s (k+a) u := by
  have hl : index 44 k u + 45*a = index 44 (k+a) u := by unfold index; ring
  have hr : index 44 k u + 1*a = index 44 k (u+a) := by unfold index; ring
  cases ch <;> simp only [power, reduceCtorEq,ite_false,ite_true,hl,hr] <;>
    rw [lookup_slab _ _ _ _ (by omega)]

lemma partial_node (ch : Channel) (s k u : ℕ) (x v c : ℤ) (e : ℕ) (h : k+u+e ≤ 44) :
    (((List.range (e+1)).map fun a =>
      ((x*v)*(c*P3.weight (cutAt ch) e a * (if isDeriv ch then (a:ℤ) else 1))) *
        lookup (topDigit 44) (index 44 k u + power ch*a) (slab 44 (basis ch s))).sum) =
    v * (c * (x * node ch s e u k)) := by
  rw [node,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
     Finset.mul_sum, Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have := Finset.mem_range.mp ha
  rw [term_lookup _ _ _ _ _ (by omega)]
  ring

lemma pair_node (ch : Channel) (s k : ℕ) (l : List ℕ) (z : ℕ) (p : Series)
    (hp : ∀ t ∈ p, k + deg l + t.1 ≤ 44) :
    trace 44 (basis ch s)
      (conv (scaleP z (translated k (packet l))) (R4.shifted (cutAt ch) (power ch) (isDeriv ch) p)) =
      (z:ℤ) * (p.map (fun t => t.2 * applyT l (fun u => node ch s t.1 u k) 0)).sum := by
  rw [trace,atDigit_conv,conv,sum_pairs,scaleP,translated,List.map_map,List.map_map]
  simp only [Function.comp_def,R4.shifted,sum_pairs,List.map_map,applyT_packet,polyAt,zero_add]
  rw [B2.swap_lists]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun t ht => ?_
  rw [← List.sum_map_mul_left,← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun u hu => ?_
  have h := hp t ht
  have := packet_bound hu
  exact partial_node ch s k u.1 u.2 z t.2 t.1 (by omega)

lemma trace_split {α : Type} (ch : Channel) (s : ℕ) (rs : List α)
    (f : α → Series) (q : Series) :
    trace 44 (basis ch s) (conv (rs.flatMap f) q) =
      (rs.map (fun p => trace 44 (basis ch s) (conv (f p) q))).sum := by
  simp only [trace,atDigit_conv]
  simp only [conv,sum_pairs]

lemma core_eq (ch : Channel) (s : ℕ) (rs : List Row) (h : C3.validRows rs) :
    core ch s rs = Bgp212Simplex.rowsZ
      (fun a e => A3.eval s 0 (44-s) a (node ch s e) 0 0) rs := by
  rw [core,sectionP,trace_flat,uv_rows]
  apply congrArg List.sum
  refine List.map_congr_left fun r hr => ?_
  rw [inputP,rowY,trace_split]
  apply congrArg List.sum
  refine List.map_congr_left fun p hp => ?_
  rw [amt_spec,coeffN_spec,pair_node]
  intro t ht
  have hd := h r hr t ht
  rw [uv_deg] at hd
  have hsplit := deg_split (b:=p.1) (c:=p.2) hp
  omega

lemma node_sum (s e i j : ℕ) (hs : 1 ≤ s) (h8 : s ≤ 8) (h : e+i+j ≤ 44) :
    C3.lowerKernel s 0 e i j = node .full s e i j +
      if s < 8 then ((s:ℤ)+1)*(node .left s e i j + node .corr s e i j +
        node .right s e i j) else 0 := by
  rw [P3.lower_zero _ _ _ _ _ hs h8 (by decide) h]
  by_cases hl : s < 8
  · simp only [hl,ite_true,node,Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.mp ha
    simp only [P3.weightedZero,hl,ite_true,cutAt,isDeriv,basis,reduceCtorEq,ite_false,
      N4.alpha_spec s i (j+a) hs h8 (by omega),N4.beta_spec s i (j+a) hs hl (by omega),
      N4.corr_spec s i (j+a) hs hl (by omega),N4.right_spec s (i+a) j hs hl (by omega)]
    norm_num only [Nat.cast_ofNat]
    ring
  · simp only [hl,ite_false,add_zero,node]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.mp ha
    simp only [P3.weightedZero,hl,ite_false,cutAt,isDeriv,basis,reduceCtorEq,add_zero,mul_one,
      N4.alpha_spec s i (j+a) hs h8 (by omega)]
    norm_num only [Nat.cast_ofNat]


end Bgp212.UV.XC
end
end

section
namespace Bgp212.UV.XC

noncomputable section
open YFold (fill)

private def leftCharge (b e : ℕ) := descend b (e+1)
private def rightCharge (off e : ℕ) := (e+1).factorial * 2^(off*(e+1))

private lemma leftProduct (b : ℕ) (a : List ℕ) :
    (a.map (leftCharge b)).prod = fastPowers b a := by
  induction a with
  | nil => rfl
  | cons e a ih => rw [List.map_cons,List.prod_cons,ih];rfl

private lemma rightProduct (off : ℕ) (a : List ℕ) :
    (a.map (rightCharge off)).prod = B2.shapeFac a * 2^(off*deg a) := by
  induction a with
  | nil => simp [B2.shapeFac,deg]
  | cons e a ih =>
    rw [List.map_cons,List.prod_cons,ih,rightCharge]
    change _ = ((e+1).factorial * B2.shapeFac a) * 2^(off*((e+1)+deg a))
    rw [Nat.mul_add,pow_add]
    ring

private lemma fill_nil (f : ℕ → ℕ) (s : ℕ) : fill f s (0 : Bag) = 1 := by
  change fill f s (([] : List ℕ) : Bag) = 1
  rw [YFold.fill_list]
  simp [nmon,repeats,Nat.div_self (Nat.factorial_pos s)]

private lemma total_nil (f g : ℕ → ℕ) (s t : ℕ) :
    YFold.total (fill f s) (fill g t) 0 = 1 := by
  have h : diag 0 = {(0,0)} := by ext p; simp [mem_diag,Prod.ext_iff]
  simp [YFold.total,h,fill_nil]

lemma recY_exact (b off : ℕ) (a : List ℕ) (s t : ℕ) :
    recY b off a s t = YFold.total (fill (leftCharge b) s) (fill (rightCharge off) t) a := by
  induction a generalizing s t with
  | nil => rw [recY,Multiset.coe_nil,total_nil]
  | cons e a ih =>
    let u := leftCharge b
    let v := rightCharge off
    have h := YFold.total_step u v s t e (a : Bag)
    rw [Multiset.coe_count,Multiset.cons_coe] at h
    have pos : 0 < a.count e + 1 := by omega
    rw [recY]
    change ((_+_) / (a.count e + 1)) = _
    rw [← Nat.mul_div_cancel_left (YFold.total (fill u s) (fill v t) (↑(e::a))) pos,h]
    apply congrArg (· / (a.count e + 1))
    congr 1
    · split
      · subst s; simp
      · rw [ih];rfl
    · split
      · subst t; simp
      · rw [ih,Nat.shiftLeft_eq]
        dsimp only [u,v,rightCharge]
        ring

lemma recY_split (b off : ℕ) (a : List ℕ) (s t : ℕ) :
    recY b off a s t =
    ((splits a).map fun p => (fastPowers b p.1 *
      (nmon p.1 s * nmon p.2 t * B2.shapeFac p.2)) <<< (off*deg p.2)).sum := by
  rw [recY_exact,YFold.total,diag_list,List.sum_toFinset _ (splits_nodup a),List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_def,key,YFold.fill_list,leftProduct,rightProduct,Nat.shiftLeft_eq]
  ring

theorem fastY_spec (s : ℕ) (a : List ℕ) : fastY s a = y s a := by
  rw [fastY,recY_split,y]
  apply congrArg List.sum
  refine List.map_congr_left fun p _ => ?_
  rw [multiple_spec,← coeffN_spec,coeffN,mul_assoc 1632,mul_assoc]

theorem fastYMass_spec (s : ℕ) (a : List ℕ) : fastYMass s a = yMass s a := by
  rw [fastYMass,recY_split,yMass]
  apply congrArg List.sum
  refine List.map_congr_left fun p _ => ?_
  rw [multiple_spec,← coeffN_spec,coeffN,zero_mul,Nat.shiftLeft_zero,mul_assoc]



end
end Bgp212.UV.XC
end

section
namespace Bgp212.UV.XC
open B2 (Row)
def value (ch : Channel) (s : ℕ) (rs : List Row) : ℤ :=
  extract Z 44 (acc ch s rs * source ch s)
def combined (s : ℕ) (rs : List Row) : ℤ :=
  value .full s rs + if s < 8 then ((s:ℤ)+1) *
    (value .left s rs + value .corr s rs + value .right s rs) else 0
def checkX (s : ℕ) (rs : List Row) (v : ℤ) : Prop :=
  test .full s rs ∧
  (s < 8 → test .left s rs ∧ test .corr s rs ∧ test .right s rs) ∧
  combined s rs = v
instance (s : ℕ) (rs : List Row) (v : ℤ) : Decidable (checkX s rs v) := by
  unfold checkX; infer_instance
end Bgp212.UV.XC
end

section
namespace Bgp212.UV.XC
open B2 (Row)
theorem read_ok (s : ℕ) (rs : List Row) (v : ℤ) (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hc : checkX s rs v) : expected s rs = v := by
  rw [← hc.2.2, combined,expected]
  have ha : core .full s rs = value .full s rs :=
    core_read .full s rs (S4Fast.alphaPack s) (S4Fast.alpha_spec s h1 h8)
      (S4.alpha_bound s h1 h8) hc.1
  rw [ha]
  by_cases hs : s < 8
  · obtain ⟨hh,hg,hw⟩ := hc.2.1 hs
    have hl : core .left s rs = value .left s rs :=
      core_read .left s rs (S4Fast.betaPack s) (S4Fast.beta_spec s h1 hs)
        (S4.beta_bound s h1 hs) hh
    have hd : core .corr s rs = value .corr s rs :=
      core_read .corr s rs (S4Fast.corrPack s) (S4Fast.corr_spec s h1 hs)
        (S4.corr_bound s h1 hs) hg
    have hr : core .right s rs = value .right s rs :=
      core_read .right s rs (S4Fast.rightPack s) (S4Fast.right_spec s h1 hs)
        (S4.right_bound s h1 hs) hw
    rw [hl,hd,hr]
  · simp only [hs,ite_false]

lemma core_append (ch : Channel) (s : ℕ) (as bs : List Row) :
    core ch s (as++bs) = core ch s as + core ch s bs := by
  simp only [core,sectionP,trace_flat,List.map_append,List.sum_append]
lemma expected_append (s : ℕ) (as bs : List Row) :
    expected s (as++bs) = expected s as + expected s bs := by
  simp only [expected,core_append]
  split <;> ring
lemma expected_empty (s : ℕ) : expected s [] = 0 := by
  simp [expected,core,sectionP,trace,B2.atDigit,B2.conv]

def blockOK (_s : ℕ) (pieces : List (List Row × ℤ)) (rs : List Row) (v : ℤ) : Prop :=
  (pieces.map Prod.fst).flatten = rs ∧ (pieces.map Prod.snd).sum = v
theorem assemble (s : ℕ) (rs : List Row) (v : ℤ) (pieces : List (List Row × ℤ))
    (h : ∀ p ∈ pieces, expected s p.1 = p.2) (hh : blockOK s pieces rs v) :
    expected s rs = v := by
  rw [← hh.1,← hh.2]
  clear hh
  induction pieces with
  | nil => simp [expected_empty]
  | cons p l ih =>
    rw [List.map_cons,List.flatten_cons,List.map_cons,List.sum_cons,expected_append,
      h p (by simp),ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]


end Bgp212.UV.XC
end

section
namespace Bgp212.UV.XC
open B2 (Row)
def covered (p : List Task) := (p.map Prod.fst).flatten
def amount (p : List Task) := (p.map Prod.snd).sum
def certified (s : ℕ) (p : List Task) := ∀ a ∈ p, checkX s a.1 a.2
lemma certified_cons (s : ℕ) (l : List Row) (v : ℤ) (p : List Task)
    (hv : checkX s l v) (hp : certified s p) : certified s ((l,v)::p) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h
  · exact hv
  · exact hp a h
lemma certified_nil (s : ℕ) : certified s [] := fun _ h => by simp at h
theorem finished {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ 8) (p : List Task) (hp : certified s p) :
    expected s (covered p) = amount p :=
  assemble _ _ _ p (fun q hq => read_ok _ _ _ h1 h2 (hp q hq)) ⟨rfl,rfl⟩

end Bgp212.UV.XC
end

section
noncomputable section
namespace Bgp212.UV.XC
open B2 (Series Row)
open Bgp212Simplex (rowsZ seriesZ)

abbrev Rules := ℕ → ℕ → ℕ → ℤ
def bill (s : ℕ) (F : Rules) (rs : List Row) :=
  rowsZ (fun a e => A3.eval s 0 (44-s) a (F e) 0 0) rs
lemma a3sum (s : ℕ) (F G : A3.Weight) (a : List ℕ) (u v m : ℕ) :
    A3.eval s 0 m a (fun i j => F i j + G i j) u v =
      A3.eval s 0 m a F u v + A3.eval s 0 m a G u v := by
  induction s generalizing a u v with
  | zero => rw [A3.eval_zero,A3.eval_zero,A3.eval_zero,mul_add]
  | succ s ih =>
    simp only [A3.eval_succ_left,ih,mul_add,Finset.sum_add_distrib]
    ring
lemma a3mul (s : ℕ) (F : A3.Weight) (c : ℤ) (a : List ℕ) (u v m : ℕ) :
    A3.eval s 0 m a (fun i j => c * F i j) u v = c*A3.eval s 0 m a F u v := by
  have h (x y : ℤ) : x * (c * y) = c * (x*y) := mul_left_comm _ _ _
  induction s generalizing a u v with
  | zero => rw [A3.eval_zero,A3.eval_zero,h]
  | succ s ih =>
    simp only [A3.eval_succ_left,ih,h,← Finset.mul_sum,mul_add]
lemma bill_add (s : ℕ) (F G : Rules) (rs : List Row) :
    bill s (fun e i j => F e i j + G e i j) rs = bill s F rs + bill s G rs := by
  simp only [bill,rowsZ,seriesZ,a3sum,mul_add,List.sum_map_add]
lemma bill_mul (s : ℕ) (F : Rules) (c : ℤ) (rs : List Row) :
    bill s (fun e i j => c * F e i j) rs = c * bill s F rs := by
  have h (x y : ℤ) : x * (c * y) = c * (x*y) := mul_left_comm _ _ _
  simp only [bill,rowsZ,seriesZ,a3mul,h,List.sum_map_mul_left]
lemma bill_congr (s : ℕ) (F G : Rules) (rs : List Row) (hr : C3.validRows rs)
    (h : ∀ e i j, e+i+j ≤ 44 → F e i j = G e i j) :
    bill s F rs = bill s G rs := by
  unfold bill rowsZ seriesZ
  apply congrArg List.sum
  refine List.map_congr_left fun r hr' => ?_
  apply congrArg List.sum
  refine List.map_congr_left fun z hz => ?_
  have ht := hr r hr' z hz
  rw [uv_deg] at ht
  exact congrArg (z.2 * ·) (A3.eval_congr _ _ _ _ _ _ _ _ (fun i j h' => h _ i j (by omega)))

lemma expected_eq (s : ℕ) (hs : 1 ≤ s) (h8 : s ≤ 8) (rs : List Row) (hr : C3.validRows rs) :
    expected s rs = bill s (C3.lowerKernel s 0) rs := by
  rw [expected,core_eq _ s rs hr,core_eq _ s rs hr,core_eq _ s rs hr,core_eq _ s rs hr]
  by_cases h : s < 8
  · rw [ite_eq_left h]
    change bill s (node .full s) rs + ((s:ℤ)+1) *
      (bill s (node .left s) rs + bill s (node .corr s) rs + bill s (node .right s) rs) = _
    rw [← bill_add,← bill_add,← bill_mul,← bill_add]
    apply bill_congr _ _ _ _ hr
    intro e i j ht
    rw [node_sum s e i j hs h8 ht,ite_eq_left h]
  · rw [ite_eq_right h,add_zero]
    change bill s (node .full s) rs = _
    apply bill_congr _ _ _ _ hr
    intro e i j ht
    rw [node_sum s e i j hs h8 ht,ite_eq_right h,add_zero]

theorem row_eq (s : ℕ) (hs : 1 ≤ s) (h8 : s ≤ 8) :
    rowZ s 0 = expected s SquareH.rows := by
  rw [rowZ,C3.lift_price _ _ _ SquareH.square_eval,expected_eq s hs h8 _ C3.valid_squareRows]
  have he : B2.shapePrice (head 44 s) (tail 44 s 0) =
      fun a e => A3.eval s 0 (44-s) a (C3.lowerKernel s 0 e) 0 0 := by
    funext c e
    rw [C3.shapePrice_eq _ _ (head_disj ..),head_card (by omega),tail_card (by omega)]
    rfl
  rw [he,bill]

end Bgp212.UV.XC
end
end

section
namespace Bgp212.UV.XC
open B2 (Row)

theorem checkRec_spec (s : ℕ) (rs : List Row) (v : ℤ) : checkRec s rs v ↔ checkX s rs v := by
  have hv (ch : Channel) : recRow ch s = fastRow ch s := by
    funext r
    simp only [recRow,fastRow,fastY_spec]
  have hm (ch : Channel) : recMass ch s = fastMass ch s := by
    funext r
    simp only [recMass,fastMass,fastYMass_spec]
  simp only [checkRec,checkX,recTest,recCombined,recValue,hv,hm,test,costAcc,combined,value,acc]

theorem rec_read (s : ℕ) (rs : List Row) (v : ℤ) (h1 : 1 ≤ s) (h8 : s ≤ 8)
    (hc : checkRec s rs v) : expected s rs = v :=
  read_ok s rs v h1 h8 ((checkRec_spec s rs v).mp hc)



end Bgp212.UV.XC
end

section
section
namespace Bgp212.UV.XC.XC1B0
open SquareH
noncomputable section
theorem block : expected 1 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B0.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B0.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B0.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B0.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B0.p8.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p9.property.1)
  exact certified_nil 1
end
end Bgp212.UV.XC.XC1B0
end

section
namespace Bgp212.UV.XC.XC2B0
open SquareH
noncomputable section
theorem block : expected 2 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B0.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B0.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B0.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B0.p7.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p8.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B0.p9.property.2)
  exact certified_nil 2
end
end Bgp212.UV.XC.XC2B0
end

section
namespace Bgp212.UV.XC.XC1B1
open SquareH
noncomputable section
theorem block : expected 1 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B1.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B1.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B1.p5.property.2)
  exact certified_nil 1
end
end Bgp212.UV.XC.XC1B1
end

section
namespace Bgp212.UV.XC.XC2B1
open SquareH
noncomputable section
theorem block : expected 2 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B1.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B1.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B1.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  exact certified_nil 2
end
end Bgp212.UV.XC.XC2B1
end

section
namespace Bgp212.UV.XC.XC1B2
open SquareH
noncomputable section
theorem block : expected 1 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B2.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B2.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B2.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  exact certified_nil 1
end
end Bgp212.UV.XC.XC1B2
end

section
namespace Bgp212.UV.XC.XC2B2
open SquareH
noncomputable section
theorem block : expected 2 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B2.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B2.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B2.p5.property.2)
  exact certified_nil 2
end
end Bgp212.UV.XC.XC2B2
end

section
namespace Bgp212.UV.XC.XC1B3
open SquareH
noncomputable section
theorem block : expected 1 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B3.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B3.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC2B3.p5.property.2)
  exact certified_nil 1
end
end Bgp212.UV.XC.XC1B3
end

section
namespace Bgp212.UV.XC.XC2B3
open SquareH
noncomputable section
theorem block : expected 2 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B3.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B3.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC1B3.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  exact certified_nil 2
end
end Bgp212.UV.XC.XC2B3
end

section
namespace Bgp212.UV.XC.XC3B0
open SquareH
noncomputable section
theorem block : expected 3 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B0.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B0.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B0.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B0.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B0.p8.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p9.property.1)
  exact certified_nil 3
end
end Bgp212.UV.XC.XC3B0
end

section
namespace Bgp212.UV.XC.XC4B0
open SquareH
noncomputable section
theorem block : expected 4 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B0.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B0.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B0.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B0.p7.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p8.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B0.p9.property.2)
  exact certified_nil 4
end
end Bgp212.UV.XC.XC4B0
end

section
namespace Bgp212.UV.XC.XC3B1
open SquareH
noncomputable section
theorem block : expected 3 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B1.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B1.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B1.p5.property.2)
  exact certified_nil 3
end
end Bgp212.UV.XC.XC3B1
end

section
namespace Bgp212.UV.XC.XC4B1
open SquareH
noncomputable section
theorem block : expected 4 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B1.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B1.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B1.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  exact certified_nil 4
end
end Bgp212.UV.XC.XC4B1
end

section
namespace Bgp212.UV.XC.XC3B2
open SquareH
noncomputable section
theorem block : expected 3 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B2.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B2.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B2.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  exact certified_nil 3
end
end Bgp212.UV.XC.XC3B2
end

section
namespace Bgp212.UV.XC.XC4B2
open SquareH
noncomputable section
theorem block : expected 4 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B2.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B2.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B2.p5.property.2)
  exact certified_nil 4
end
end Bgp212.UV.XC.XC4B2
end

section
namespace Bgp212.UV.XC.XC3B3
open SquareH
noncomputable section
theorem block : expected 3 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B3.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B3.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC4B3.p5.property.2)
  exact certified_nil 3
end
end Bgp212.UV.XC.XC3B3
end

section
namespace Bgp212.UV.XC.XC4B3
open SquareH
noncomputable section
theorem block : expected 4 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B3.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B3.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC3B3.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  exact certified_nil 4
end
end Bgp212.UV.XC.XC4B3
end

section
namespace Bgp212.UV.XC.XC5B0
open SquareH
noncomputable section
theorem block : expected 5 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B0.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B0.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B0.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B0.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B0.p8.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p9.property.1)
  exact certified_nil 5
end
end Bgp212.UV.XC.XC5B0
end

section
namespace Bgp212.UV.XC.XC6B0
open SquareH
noncomputable section
theorem block : expected 6 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B0.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B0.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B0.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B0.p7.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p8.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B0.p9.property.2)
  exact certified_nil 6
end
end Bgp212.UV.XC.XC6B0
end

section
namespace Bgp212.UV.XC.XC5B1
open SquareH
noncomputable section
theorem block : expected 5 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B1.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B1.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B1.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B1.p7.property.2)
  exact certified_nil 5
end
end Bgp212.UV.XC.XC5B1
end

section
namespace Bgp212.UV.XC.XC6B1
open SquareH
noncomputable section
theorem block : expected 6 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B1.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B1.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B1.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B1.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  exact certified_nil 6
end
end Bgp212.UV.XC.XC6B1
end

section
namespace Bgp212.UV.XC.XC5B2
open SquareH
noncomputable section
theorem block : expected 5 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B2.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B2.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B2.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B2.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  exact certified_nil 5
end
end Bgp212.UV.XC.XC5B2
end

section
namespace Bgp212.UV.XC.XC6B2
open SquareH
noncomputable section
theorem block : expected 6 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B2.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B2.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B2.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B2.p7.property.2)
  exact certified_nil 6
end
end Bgp212.UV.XC.XC6B2
end

section
namespace Bgp212.UV.XC.XC5B3
open SquareH
noncomputable section
theorem block : expected 5 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B3.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B3.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B3.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC6B3.p7.property.2)
  exact certified_nil 5
end
end Bgp212.UV.XC.XC5B3
end

section
namespace Bgp212.UV.XC.XC6B3
open SquareH
noncomputable section
theorem block : expected 6 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B3.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B3.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B3.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC5B3.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  exact certified_nil 6
end
end Bgp212.UV.XC.XC6B3
end

section
namespace Bgp212.UV.XC.XC7B0
open SquareH
noncomputable section
theorem block : expected 7 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B0.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B0.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B0.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B0.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B0.p8.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p9.property.1)
  exact certified_nil 7
end
end Bgp212.UV.XC.XC7B0
end

section
namespace Bgp212.UV.XC.XC8B0
open SquareH
noncomputable section
theorem block : expected 8 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B0.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B0.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B0.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B0.p7.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p8.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B0.p9.property.2)
  exact certified_nil 8
end
end Bgp212.UV.XC.XC8B0
end

section
namespace Bgp212.UV.XC.XC7B1
open SquareH
noncomputable section
theorem block : expected 7 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B1.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B1.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B1.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B1.p7.property.2)
  exact certified_nil 7
end
end Bgp212.UV.XC.XC7B1
end

section
namespace Bgp212.UV.XC.XC8B1
open SquareH
noncomputable section
theorem block : expected 8 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B1.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B1.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B1.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B1.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  exact certified_nil 8
end
end Bgp212.UV.XC.XC8B1
end

section
namespace Bgp212.UV.XC.XC7B2
open SquareH
noncomputable section
theorem block : expected 7 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B2.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B2.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B2.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B2.p6.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p7.property.1)
  exact certified_nil 7
end
end Bgp212.UV.XC.XC7B2
end

section
namespace Bgp212.UV.XC.XC8B2
open SquareH
noncomputable section
theorem block : expected 8 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B2.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B2.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B2.p5.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p6.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B2.p7.property.2)
  exact certified_nil 8
end
end Bgp212.UV.XC.XC8B2
end

section
namespace Bgp212.UV.XC.XC7B3
open SquareH
noncomputable section
theorem block : expected 7 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p0.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B3.p1.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p2.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B3.p3.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p4.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC8B3.p5.property.2)
  exact certified_nil 7
end
end Bgp212.UV.XC.XC7B3
end

section
namespace Bgp212.UV.XC.XC8B3
open SquareH
noncomputable section
theorem block : expected 8 (covered pieces) = amount pieces := by
  apply finished (by decide) (by decide) pieces
  unfold pieces
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B3.p0.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p1.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B3.p2.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p3.property.1)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp Bgp212.UV.XC.XC7B3.p4.property.2)
  apply certified_cons _ _ _ _ ((checkRec_spec _ _ _).mp p5.property.1)
  exact certified_nil 8
end
end Bgp212.UV.XC.XC8B3
end

noncomputable section
namespace Bgp212.UV.XC
open SquareH

def certifiedRow1 : {value : ℤ // rowZ 1 0 = value} := ⟨targetZ 1 0, by
  have he : covered XC1B0.pieces ++ covered XC1B1.pieces ++ covered XC1B2.pieces ++ covered XC1B3.pieces = rows := by decide +kernel
  have hv : amount XC1B0.pieces + amount XC1B1.pieces + amount XC1B2.pieces + amount XC1B3.pieces = targetZ 1 0 := by decide +kernel
  rw [row_eq 1 (by decide) (by decide),← he,expected_append,expected_append,expected_append,
    XC1B0.block, XC1B1.block, XC1B2.block, XC1B3.block]
  exact hv⟩

theorem row1 : rowZ 1 0 = targetZ 1 0 := certifiedRow1.property

def certifiedRow2 : {value : ℤ // rowZ 2 0 = value} := ⟨targetZ 2 0, by
  have he : covered XC2B0.pieces ++ covered XC2B1.pieces ++ covered XC2B2.pieces ++ covered XC2B3.pieces = rows := by decide +kernel
  have hv : amount XC2B0.pieces + amount XC2B1.pieces + amount XC2B2.pieces + amount XC2B3.pieces = targetZ 2 0 := by decide +kernel
  rw [row_eq 2 (by decide) (by decide),← he,expected_append,expected_append,expected_append,
    XC2B0.block, XC2B1.block, XC2B2.block, XC2B3.block]
  exact hv⟩

theorem row2 : rowZ 2 0 = targetZ 2 0 := certifiedRow2.property

def certifiedRow3 : {value : ℤ // rowZ 3 0 = value} := ⟨targetZ 3 0, by
  have he : covered XC3B0.pieces ++ covered XC3B1.pieces ++ covered XC3B2.pieces ++ covered XC3B3.pieces = rows := by decide +kernel
  have hv : amount XC3B0.pieces + amount XC3B1.pieces + amount XC3B2.pieces + amount XC3B3.pieces = targetZ 3 0 := by decide +kernel
  rw [row_eq 3 (by decide) (by decide),← he,expected_append,expected_append,expected_append,
    XC3B0.block, XC3B1.block, XC3B2.block, XC3B3.block]
  exact hv⟩

theorem row3 : rowZ 3 0 = targetZ 3 0 := certifiedRow3.property

def certifiedRow4 : {value : ℤ // rowZ 4 0 = value} := ⟨targetZ 4 0, by
  have he : covered XC4B0.pieces ++ covered XC4B1.pieces ++ covered XC4B2.pieces ++ covered XC4B3.pieces = rows := by decide +kernel
  have hv : amount XC4B0.pieces + amount XC4B1.pieces + amount XC4B2.pieces + amount XC4B3.pieces = targetZ 4 0 := by decide +kernel
  rw [row_eq 4 (by decide) (by decide),← he,expected_append,expected_append,expected_append,
    XC4B0.block, XC4B1.block, XC4B2.block, XC4B3.block]
  exact hv⟩

theorem row4 : rowZ 4 0 = targetZ 4 0 := certifiedRow4.property

def certifiedRow5 : {value : ℤ // rowZ 5 0 = value} := ⟨targetZ 5 0, by
  have he : covered XC5B0.pieces ++ covered XC5B1.pieces ++ covered XC5B2.pieces ++ covered XC5B3.pieces = rows := by decide +kernel
  have hv : amount XC5B0.pieces + amount XC5B1.pieces + amount XC5B2.pieces + amount XC5B3.pieces = targetZ 5 0 := by decide +kernel
  rw [row_eq 5 (by decide) (by decide),← he,expected_append,expected_append,expected_append,
    XC5B0.block, XC5B1.block, XC5B2.block, XC5B3.block]
  exact hv⟩

theorem row5 : rowZ 5 0 = targetZ 5 0 := certifiedRow5.property

def certifiedRow6 : {value : ℤ // rowZ 6 0 = value} := ⟨targetZ 6 0, by
  have he : covered XC6B0.pieces ++ covered XC6B1.pieces ++ covered XC6B2.pieces ++ covered XC6B3.pieces = rows := by decide +kernel
  have hv : amount XC6B0.pieces + amount XC6B1.pieces + amount XC6B2.pieces + amount XC6B3.pieces = targetZ 6 0 := by decide +kernel
  rw [row_eq 6 (by decide) (by decide),← he,expected_append,expected_append,expected_append,
    XC6B0.block, XC6B1.block, XC6B2.block, XC6B3.block]
  exact hv⟩

theorem row6 : rowZ 6 0 = targetZ 6 0 := certifiedRow6.property

def certifiedRow7 : {value : ℤ // rowZ 7 0 = value} := ⟨targetZ 7 0, by
  have he : covered XC7B0.pieces ++ covered XC7B1.pieces ++ covered XC7B2.pieces ++ covered XC7B3.pieces = rows := by decide +kernel
  have hv : amount XC7B0.pieces + amount XC7B1.pieces + amount XC7B2.pieces + amount XC7B3.pieces = targetZ 7 0 := by decide +kernel
  rw [row_eq 7 (by decide) (by decide),← he,expected_append,expected_append,expected_append,
    XC7B0.block, XC7B1.block, XC7B2.block, XC7B3.block]
  exact hv⟩

theorem row7 : rowZ 7 0 = targetZ 7 0 := certifiedRow7.property

def certifiedRow8 : {value : ℤ // rowZ 8 0 = value} := ⟨targetZ 8 0, by
  have he : covered XC8B0.pieces ++ covered XC8B1.pieces ++ covered XC8B2.pieces ++ covered XC8B3.pieces = rows := by decide +kernel
  have hv : amount XC8B0.pieces + amount XC8B1.pieces + amount XC8B2.pieces + amount XC8B3.pieces = targetZ 8 0 := by decide +kernel
  rw [row_eq 8 (by decide) (by decide),← he,expected_append,expected_append,expected_append,
    XC8B0.block, XC8B1.block, XC8B2.block, XC8B3.block]
  exact hv⟩

theorem row8 : rowZ 8 0 = targetZ 8 0 := certifiedRow8.property

theorem cells_verified (s : ℕ) (h : 1 ≤ s) (h8 : s ≤ 8) :
    rowZ s 0 = targetZ s 0 := by
  interval_cases s
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
end Bgp212.UV.XC
end
end
