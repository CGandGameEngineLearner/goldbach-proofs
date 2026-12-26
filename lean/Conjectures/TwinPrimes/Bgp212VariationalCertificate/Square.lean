import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck0
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck1
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck2
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck3
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck4
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck5
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck6
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Moments

section
namespace Bgp212.SquareH
open B2
def Realizes (w : ℝ) (c : Chunk) (y : ℝ) : Prop :=
  ∃ p : Series, pack p = c ∧ seriesAt p w = y

noncomputable def keyPower {n : ℕ} (v : List ℕ) (x : V n) : ℝ :=
  (v.map fun r => symm [r] x).prod

noncomputable def value {n : ℕ} (k : Key) (x : V n) : ℝ :=
  keyPower k.1 x * symm k.2 x

def Means {n : ℕ} (w : ℝ) (x : V n) (l : Bag) (z : ℝ) : Prop :=
  match l with
  | [] => z = 0
  | (k,c)::t => ∃ a b : ℝ, Realizes w c a ∧ Means w x t b ∧ a * value k x + b = z

end Bgp212.SquareH
end

section
namespace Bgp212.SquareH

variable {w y z : ℝ} {c d : Chunk} {n : ℕ} {x : V n} {l t : Bag}

theorem real_pack (w : ℝ) (p : B2.Series) : Realizes w (pack p) (seriesAt p w) :=
  ⟨p, rfl, rfl⟩

theorem real_add (h : Realizes w c y) (g : Realizes w d z) :
    Realizes w (addC c d) (y + z) := by
  obtain ⟨p, rfl, rfl⟩ := h
  obtain ⟨q, rfl, rfl⟩ := g
  exact ⟨p ++ q, by simp only [pack, addC, B2.enc, B2.massP, List.map_append, List.sum_append], by simp [seriesAt]⟩

theorem real_mul (h : Realizes w c y) (g : Realizes w d z) :
    Realizes w (mulC c d) (y * z) := by
  obtain ⟨p, rfl, rfl⟩ := h
  obtain ⟨q, rfl, rfl⟩ := g
  refine ⟨B2.conv p q, ?_, seriesAt_conv p q w⟩
  simp only [pack, mulC, ← B2.evalZ_enc, B2.eval_conv, B2.mass_conv]

theorem real_neg (h : Realizes w c y) : Realizes w (negC c) (-y) := by
  obtain ⟨p, rfl, rfl⟩ := h
  let flip : B2.Coeff → B2.Coeff := fun u => (u.1, -u.2)
  have hflip : B2.enc (p.map flip) = -B2.enc p ∧
      B2.massP (p.map flip) = B2.massP p ∧ seriesAt (p.map flip) w = -seriesAt p w := by
    induction p with
    | nil => simp only [B2.enc, B2.massP, seriesAt, List.map_nil, List.sum_nil, neg_zero, and_self]
    | cons u p ih =>
      simp only [B2.enc, B2.massP, seriesAt, List.map_cons, List.sum_cons, flip,
        neg_mul, Int.natAbs_neg, Int.cast_neg, neg_add] at ih ⊢
      rw [ih.1, ih.2.1, ih.2.2]
      exact ⟨rfl, rfl, rfl⟩
  exact ⟨p.map flip, Prod.ext hflip.1 hflip.2.1, hflip.2.2⟩

theorem real_scale (k : ℕ) (h : Realizes w c y) :
    Realizes w (scaleC k c) ((k : ℝ) * y) := by
  obtain ⟨p, rfl, rfl⟩ := h
  refine ⟨B2.scaleP k p, ?_, seriesAt_scaleP k p w⟩
  simp only [pack, scaleC, ← B2.evalZ_enc, B2.eval_scaleP, B2.mass_scaleP]

theorem real_zero (h : Realizes w c y) (he : zeroC c = true) : y = 0 := by
  obtain ⟨p, rfl, rfl⟩ := h
  simp only [zeroC, pack, Bool.and_eq_true, beq_iff_eq] at he
  exact encoded_zero p he.1 (of_decide_eq_true he.2) w

theorem means_append (h : Means w x l y) (g : Means w x t z) :
    Means w x (l ++ t) (y + z) := by
  induction l generalizing y with
  | nil =>
    change y = 0 at h
    rw [h, zero_add, List.nil_append]
    exact g
  | cons u l ih =>
    obtain ⟨k,c⟩ := u
    rw [Means] at h
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    rw [List.cons_append, Means]
    exact ⟨a,b+z,ha,ih hb,(add_assoc _ _ _).symm⟩

theorem means_zero (h : Means w x l y) (he : l.all (fun e => zeroC e.2) = true) :
    y = 0 := by
  induction l generalizing y with
  | nil => exact h
  | cons u l ih =>
    obtain ⟨k,c⟩ := u
    rw [Means] at h
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    rw [List.all_cons, Bool.and_eq_true] at he
    rw [real_zero ha he.1, ih hb he.2, zero_mul, add_zero]

end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
open Bgp212

theorem ins_perm (r : ℕ) (a : List ℕ) : (ins r a).Perm (r::a) := by
  induction a with
  | nil => exact List.Perm.refl _
  | cons j t ih =>
    rw [ins]
    split
    · exact List.Perm.refl _
    · exact (ih.cons j).trans (List.Perm.swap r j t)

theorem joins_perm (a b : List ℕ) : (joins a b).Perm (a++b) := by
  unfold joins
  induction a with
  | nil => exact List.Perm.refl _
  | cons r a ih =>
    rw [List.foldr_cons,List.cons_append]
    exact (ins_perm _ _).trans (ih.cons r)

private theorem unique_erase (l : List ℕ) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | t::b =>
    rw [List.eraseDups_cons,List.nodup_cons]
    have : (b.filter fun j => !j == t).length < b.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    exact ⟨by simp [List.mem_eraseDups],unique_erase _⟩
termination_by l.length

private theorem erase_set (b : List ℕ) : b.eraseDups.toFinset = b.toFinset := by
  ext t
  simp [List.mem_eraseDups]

variable {n : ℕ} {w y : ℝ} {x : V n} {c : Chunk}

/-- Each distinct old exponent contributes one merged shape. Its coefficient
counts the copies of the new exponent in that shape. -/
private theorem step_tail (r : ℕ) (a b l : List ℕ) (hl : l.Nodup)
    (hc : Realizes w c y) (x : V n) :
    Means w x (l.map fun t =>
        ((a,ins (r+t+1) (b.erase t)),scaleC (b.count (r+t+1)+1) c))
      (y * keyPower a x * ∑ t ∈ l.toFinset,
        ((b.count (r+t+1)+1 : ℕ) : ℝ) * symm ((r+t+1)::b.erase t) x) := by
  induction l with
  | nil => simp [Means]
  | cons t l ih =>
    obtain ⟨ht,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,Means,List.toFinset_cons,
      Finset.sum_insert (show t ∉ l.toFinset by simpa using ht)]
    refine ⟨_,_,real_scale _ hc,ih hl,?_⟩
    simp only [value,symm_perm_shape (ins_perm _ _)]
    ring

private theorem step_one (k : Key) (hc : Realizes w c y) (x : V n) :
    Means w x (step (k,c)) (y * value k x) := by
  obtain ⟨a,b⟩ := k
  cases a with
  | nil =>
    rw [step,Means]
    exact ⟨y,0,hc,rfl,add_zero _⟩
  | cons r a =>
    have ht := step_tail r a b _ (unique_erase b) hc x
    rw [erase_set] at ht
    rw [step,Means]
    refine ⟨_,_,real_scale _ hc,ht,?_⟩
    have hpower : keyPower (r::a) x = symm [r] x * keyPower a x := by
      simp only [keyPower,List.map_cons,List.prod_cons]
    simp only [value,hpower,symm_perm_shape (ins_perm _ _)]
    rw [mul_right_comm (symm [r] x) (keyPower a x) (symm b x),p_mul]
    ring

theorem means_step {n : ℕ} {w y : ℝ} {x : V n} {l : Bag}
    (h : Means w x l y) : Means w x (l.flatMap step) y := by
  induction l generalizing y with
  | nil => exact h
  | cons e l ih =>
    obtain ⟨k,c⟩ := e
    rw [Means] at h
    obtain ⟨u,v,hu,hv,rfl⟩ := h
    rw [List.flatMap_cons]
    exact means_append (step_one k hu x) (ih hv)

end Bgp212.SquareH
end

section
namespace Bgp212.SquareH

variable {n : ℕ}

noncomputable def evalP (r : List B2.Row) (x : V n) (w : ℝ) :=
  (r.map fun a => seriesAt a.2 w * keyPower a.1 x).sum

private lemma evalRows_cons (a : B2.Row) (r : List B2.Row) (x : V n) (w : ℝ) :
    evalRows (a :: r) x w = seriesAt a.2 w * symm a.1 x + evalRows r x w := by
  unfold evalRows seriesAt
  rw [List.map_cons,List.sum_cons,← List.sum_map_mul_right]

private lemma evalP_cons (a : B2.Row) (r : List B2.Row) (x : V n) (w : ℝ) :
    evalP (a :: r) x w = seriesAt a.2 w * keyPower a.1 x + evalP r x w := rfl

theorem means_m (x : V n) (w : ℝ) (s : ℕ) (r : List B2.Row) :
    Means w x (mRows s r) (-(s:ℝ) * evalRows r x w) := by
  induction r with
  | nil => simp [mRows,evalRows,Means]
  | cons a r ih =>
    rw [mRows,List.map_cons,Means,evalRows_cons]
    refine ⟨_,_,real_neg (real_scale s (real_pack w a.2)),ih,?_⟩
    simp only [value,keyPower,List.map_nil,List.prod_nil,one_mul]
    ring

theorem means_p (x : V n) (w : ℝ) (r : List B2.Row) :
    Means w x (pRows r) (evalP r x w) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [pRows,List.map_cons,Means,evalP_cons]
    exact ⟨_,_,real_pack w a.2,ih,by rw [value,symm_nil,mul_one]⟩

private lemma power_joins (a b : List ℕ) (x : V n) :
    keyPower (joins a b) x = keyPower a x * keyPower b x := by
  unfold keyPower
  rw [((joins_perm a b).map fun i => symm [i] x).prod_eq,List.map_append,List.prod_append]

private lemma means_line (x : V n) (w : ℝ) (a : B2.Row) (bs : List B2.Row) :
    Means w x (bs.map fun b => ((joins a.1 b.1, []), mulC (pack a.2) (pack b.2)))
      ((seriesAt a.2 w * keyPower a.1 x) * evalP bs x w) := by
  induction bs with
  | nil => simp [evalP,Means]
  | cons b bs ih =>
    rw [List.map_cons,Means,evalP_cons]
    refine ⟨_,_,real_mul (real_pack w a.2) (real_pack w b.2),ih,?_⟩
    rw [value,symm_nil,mul_one,power_joins]
    ring

theorem means_prod (x : V n) (w : ℝ) (a b : List B2.Row) :
    Means w x (pProd a b) (evalP a x w * evalP b x w) := by
  induction a with
  | nil => simp [pProd,evalP,Means]
  | cons u a ih =>
    rw [pProd,List.flatMap_cons,evalP_cons,add_mul]
    exact means_append (means_line x w u b) ih

theorem means_all (x : V n) (w : ℝ) (a : List (List B2.Row × List B2.Row)) :
    Means w x (a.flatMap fun ab => pProd ab.1 ab.2)
      ((a.map fun ab => evalP ab.1 x w * evalP ab.2 x w).sum) := by
  induction a with
  | nil => rfl
  | cons ab a ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    exact means_append (means_prod x w ab.1 ab.2) ih

end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
open B2
variable {w y z : ℝ} {n : ℕ} {x : V n} {l t : Bag}

private lemma means_nil : Means w x [] 0 := rfl

lemma merge_ok (fuel : ℕ) (hl : Means w x l y) (ht : Means w x t z) :
    Means w x (mergeAux fuel l t) (y+z) := by
  induction fuel generalizing y z l t with
  | zero => exact means_append hl ht
  | succ k ih =>
    rcases l with _ | ⟨⟨a,c⟩,ls⟩
    · rw [mergeAux,show y = 0 from hl,zero_add]
      exact ht
    rcases t with _ | ⟨⟨b,d⟩,ts⟩
    · rw [show z = 0 from ht,add_zero]
      exact hl
    have hl' := hl
    have ht' := ht
    rw [Means] at hl' ht'
    obtain ⟨u,v,hu,hv,rfl⟩ := hl'
    obtain ⟨r,s,hr,hs,rfl⟩ := ht'
    rw [mergeAux]
    split
    · rename_i he
      have : a = b := beq_iff_eq.mp he
      subst b
      rw [Means]
      exact ⟨_,_,real_add hu hr,ih hv hs,by ring⟩
    · split
      · rw [Means]
        exact ⟨_,_,hu,ih hv ht,by ring⟩
      · rw [Means]
        exact ⟨_,_,hr,ih hl hs,by ring⟩

private lemma split_ok (h : Means w x (l ++ t) z) :
    ∃ a b : ℝ, Means w x l a ∧ Means w x t b ∧ z = a+b := by
  induction l generalizing z with
  | nil => exact ⟨0,z,means_nil, h, (zero_add _).symm⟩
  | cons e es ih =>
    obtain ⟨k,c⟩ := e
    rw [List.cons_append,Means] at h
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    obtain ⟨u,v,hu,hv,rfl⟩ := ih hb
    refine ⟨a * value k x + u,v,?_,hv, (add_assoc ..).symm⟩
    rw [Means]
    exact ⟨_,_,ha,hu,rfl⟩

private lemma merge_keep (h : Means w x (l ++ t) z) : Means w x (merge l t) z := by
  obtain ⟨a,b,ha,hb,rfl⟩ := split_ok h
  exact merge_ok _ ha hb

private lemma pair_ok {l : List Bag} (h : Means w x l.flatten z) :
    Means w x (pairs l).flatten z := by
  induction l using pairs.induct generalizing z with
  | case1 => exact h
  | case2 => exact h
  | case3 a b t ih =>
    rw [List.flatten_cons,List.flatten_cons,← List.append_assoc] at h
    obtain ⟨p,q,hp,hq,rfl⟩ := split_ok h
    rw [pairs,List.flatten_cons]
    exact means_append (merge_keep hp) (ih hq)

private lemma coalesce_ok (fuel : ℕ) {l : List Bag} (h : Means w x l.flatten z) :
    Means w x (coalesce fuel l) z := by
  induction fuel generalizing l with
  | zero => exact h
  | succ k ih =>
    rcases l with _|⟨a,_|⟨b,t⟩⟩
    · exact h
    · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,coalesce] using h
    · rw [coalesce]
      exact ih (pair_ok h)

private lemma adjacent_ok (h : Means w x l z) : Means w x (adjacent l).flatten z := by
  induction l using adjacent.induct generalizing z with
  | case1 => exact h
  | case2 => exact h
  | case3 a b t ih =>
    have v : Means w x (([a] ++ [b]) ++ t) z := h
    obtain ⟨p,q,hp,hq,rfl⟩ := split_ok v
    rw [adjacent,List.flatten_cons]
    exact means_append (merge_keep hp) (ih hq)

lemma means_collect (h : Means w x l z) : Means w x (collect l) z :=
  coalesce_ok _ (adjacent_ok h)

lemma means_sweep (m : ℕ) (h : Means w x l z) : Means w x (sweep m l) z := by
  induction m generalizing l with
  | zero => exact h
  | succ _ ih => exact ih (means_collect (means_step h))

lemma means_tick (m : ℕ) (h : Means w x l z) : Means w x (l.flatMap (tick m)) z := by
  induction l generalizing z with
  | nil => exact h
  | cons e t ih =>
    have v : Means w x ([e] ++ t) z := h
    obtain ⟨p,q,hp,hq,rfl⟩ := split_ok v
    rw [List.flatMap_cons]
    refine means_append ?_ (ih hq)
    rw [tick]
    split
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using means_step hp
    · exact hp

lemma means_smart (m : ℕ) (h : Means w x l z) : Means w x (smart m l) z := by
  induction m generalizing l with
  | zero => exact h
  | succ _ ih => exact ih (means_collect (means_tick _ h))

theorem audit_ok {m s : ℕ} {rs : List Row} (h : Means w x l z)
    (e : audit m s l rs = true) : z = (s:ℝ)*evalRows rs x w := by
  have k := means_zero (means_collect (means_append (means_sweep m (means_collect h)) (means_m x w s rs))) e
  linarith

theorem fast_ok {m s : ℕ} {rs : List Row} (h : Means w x l z)
    (e : fastAudit m s l rs = true) : z = (s:ℝ)*evalRows rs x w := by
  have k := means_zero (means_collect (means_append (means_smart m (means_collect h)) (means_m x w s rs))) e
  linarith

end Bgp212.SquareH
end

namespace Bgp212.SquareH.Ranked
open B2
variable {w y z : ℝ} {n : ℕ} {x : V n} {l t : Bag}

private lemma means_nil : Means w x [] 0 := rfl

lemma merge_ok (fuel : ℕ) (hl : Means w x l y) (ht : Means w x t z) :
    Means w x (mergeAux fuel l t) (y+z) := by
  induction fuel generalizing y z l t with
  | zero => exact means_append hl ht
  | succ k ih =>
    rcases l with _ | ⟨⟨a,c⟩,ls⟩
    · rw [mergeAux,show y = 0 from hl,zero_add]
      exact ht
    rcases t with _ | ⟨⟨b,d⟩,ts⟩
    · rw [show z = 0 from ht,add_zero]
      exact hl
    have hl' := hl
    have ht' := ht
    rw [Means] at hl' ht'
    obtain ⟨u,v,hu,hv,rfl⟩ := hl'
    obtain ⟨r,s,hr,hs,rfl⟩ := ht'
    rw [mergeAux]
    split
    · rw [Means]
      exact ⟨_,_,hu,ih hv ht,by ring⟩
    · split
      · rw [Means]
        exact ⟨_,_,hr,ih hl hs,by ring⟩
      · split
        · rename_i he
          have : a = b := beq_iff_eq.mp he
          subst b
          rw [Means]
          exact ⟨_,_,real_add hu hr,ih hv hs,by ring⟩
        · rw [Means]
          exact ⟨_,_,hr,ih hl hs,by ring⟩

private lemma split_ok (h : Means w x (l ++ t) z) :
    ∃ a b : ℝ, Means w x l a ∧ Means w x t b ∧ z = a+b := by
  induction l generalizing z with
  | nil => exact ⟨0,z,means_nil, h, (zero_add _).symm⟩
  | cons e es ih =>
    obtain ⟨k,c⟩ := e
    rw [List.cons_append,Means] at h
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    obtain ⟨u,v,hu,hv,rfl⟩ := ih hb
    refine ⟨a * value k x + u,v,?_,hv, (add_assoc ..).symm⟩
    rw [Means]
    exact ⟨_,_,ha,hu,rfl⟩

private lemma merge_keep (h : Means w x (l ++ t) z) : Means w x (merge l t) z := by
  obtain ⟨a,b,ha,hb,rfl⟩ := split_ok h
  exact merge_ok _ ha hb

private lemma pair_ok {l : List Bag} (h : Means w x l.flatten z) :
    Means w x (pairs l).flatten z := by
  induction l using pairs.induct generalizing z with
  | case1 => exact h
  | case2 => exact h
  | case3 a b t ih =>
    rw [List.flatten_cons,List.flatten_cons,← List.append_assoc] at h
    obtain ⟨p,q,hp,hq,rfl⟩ := split_ok h
    rw [pairs,List.flatten_cons]
    exact means_append (merge_keep hp) (ih hq)

private lemma coalesce_ok (fuel : ℕ) {l : List Bag} (h : Means w x l.flatten z) :
    Means w x (coalesce fuel l) z := by
  induction fuel generalizing l with
  | zero => exact h
  | succ k ih =>
    rcases l with _|⟨a,_|⟨b,t⟩⟩
    · exact h
    · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,coalesce] using h
    · rw [coalesce]
      exact ih (pair_ok h)

private lemma adjacent_ok (h : Means w x l z) : Means w x (adjacent l).flatten z := by
  induction l using adjacent.induct generalizing z with
  | case1 => exact h
  | case2 => exact h
  | case3 a b t ih =>
    have v : Means w x (([a] ++ [b]) ++ t) z := h
    obtain ⟨p,q,hp,hq,rfl⟩ := split_ok v
    rw [adjacent,List.flatten_cons]
    exact means_append (merge_keep hp) (ih hq)

lemma means_collect (h : Means w x l z) : Means w x (collect l) z :=
  coalesce_ok _ (adjacent_ok h)

variable {n : ℕ} {l : Bag} {x : V n} {w y : ℝ}
private lemma distribute (r : Entry → Bool) (h : Means w x l y) :
  ∃ a b, Means w x (l.filter r) a ∧ Means w x (l.filter (fun e => !r e)) b ∧ a+b=y := by
  induction l generalizing y with
  | nil => exact ⟨0,0,rfl,rfl,by rw [show y = 0 from h,add_zero]⟩
  | cons e t ih =>
    obtain ⟨k,c⟩ := e
    rw [Means] at h
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    obtain ⟨u,v,hu,hv,rfl⟩ := ih hb
    by_cases hz : r (k,c) = true
    · simp only [List.filter_cons,hz,ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
      refine ⟨a * value k x + u, v, ?_,hv, add_assoc ..⟩
      rw [Means]
      exact ⟨a,u,ha,hu,rfl⟩
    · have h0 := Bool.eq_false_iff.mpr hz
      simp only [List.filter_cons,h0,Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
      refine ⟨u, a * value k x + v, hu,?_,by ring⟩
      rw [Means]
      exact ⟨a,v,ha,hv,rfl⟩

lemma layers_mean (m : ℕ) (h : Means w x l y) : Means w x (layers m l) y := by
  induction m generalizing l with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := distribute (busy (k+1)) h
    exact ih (merge_ok _ (means_collect (means_step ha)) hb)
theorem bounded_ok {m s : ℕ} {rs : List Row} (h : Means w x l y)
    (e : boundedCheck m s l rs = true) : y = (s:ℝ)*evalRows rs x w := by
  have k := means_zero (merge_ok _ (layers_mean m (means_collect h)) (means_collect (means_m x w s rs))) e
  linarith
end Bgp212.SquareH.Ranked

section
namespace Bgp212.SquareH
open B2
variable {n : ℕ}

private theorem joined (rs : List (List Row)) (x : V n) (w : ℝ) :
    evalRows rs.flatten x w = (rs.map fun r => evalRows r x w).sum := by
  simp only [evalRows, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

private theorem joinedP (rs : List (List Row)) (x : V n) (w : ℝ) :
    evalP rs.flatten x w = (rs.map fun r => evalP r x w).sum := by
  simp only [evalP, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem byDegree : rows = [ms0,ms1,ms2,ms3,ms4,ms5,ms6,ms7,ms8,ms9,ms10,ms11,ms12,ms13,ms14,ms15,ms16,ms17,ms18,ms19,ms20].flatten := by decide +kernel

private noncomputable def levelValue (x : V n) (w : ℝ) (g : List (List Row × List Row)) :=
  (g.map fun ab => evalP ab.1 x w * evalP ab.2 x w).sum

set_option maxHeartbeats 6000000 in
private theorem all_levels (x : V n) (w : ℝ) :
    (evalP plist x w)^2 = ([ps0,ps1,ps2,ps3,ps4,ps5,ps6,ps7,ps8,ps9,ps10,ps11,ps12,ps13,ps14,ps15,ps16,ps17,ps18,ps19,ps20].map (levelValue x w)).sum := by
  rw [plist,joinedP]
  simp only [levelValue,ps0,ps1,ps2,ps3,ps4,ps5,ps6,ps7,ps8,ps9,ps10,ps11,ps12,ps13,ps14,ps15,ps16,ps17,ps18,ps19,ps20,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private lemma level0 (x : V n) (w : ℝ) :
    levelValue x w ps0 = ((13168189440000 : ℕ):ℝ) * evalRows ms0 x w :=
  fast_ok (means_all x w ps0) fast_ok0

private lemma level1 (x : V n) (w : ℝ) :
    levelValue x w ps1 = ((13168189440000 : ℕ):ℝ) * evalRows ms1 x w :=
  fast_ok (means_all x w ps1) fast_ok1

private lemma level2 (x : V n) (w : ℝ) :
    levelValue x w ps2 = ((13168189440000 : ℕ):ℝ) * evalRows ms2 x w :=
  fast_ok (means_all x w ps2) fast_ok2

private lemma level3 (x : V n) (w : ℝ) :
    levelValue x w ps3 = ((13168189440000 : ℕ):ℝ) * evalRows ms3 x w :=
  fast_ok (means_all x w ps3) fast_ok3

private lemma level4 (x : V n) (w : ℝ) :
    levelValue x w ps4 = ((13168189440000 : ℕ):ℝ) * evalRows ms4 x w :=
  fast_ok (means_all x w ps4) fast_ok4

private lemma level5 (x : V n) (w : ℝ) :
    levelValue x w ps5 = ((13168189440000 : ℕ):ℝ) * evalRows ms5 x w :=
  fast_ok (means_all x w ps5) fast_ok5

private lemma level6 (x : V n) (w : ℝ) :
    levelValue x w ps6 = ((13168189440000 : ℕ):ℝ) * evalRows ms6 x w :=
  audit_ok (means_all x w ps6) sq_ok6

private lemma level7 (x : V n) (w : ℝ) :
    levelValue x w ps7 = ((13168189440000 : ℕ):ℝ) * evalRows ms7 x w :=
  fast_ok (means_all x w ps7) fast_ok7

private lemma level8 (x : V n) (w : ℝ) :
    levelValue x w ps8 = ((13168189440000 : ℕ):ℝ) * evalRows ms8 x w :=
  fast_ok (means_all x w ps8) fast_ok8

private lemma level9 (x : V n) (w : ℝ) :
    levelValue x w ps9 = ((13168189440000 : ℕ):ℝ) * evalRows ms9 x w :=
  fast_ok (means_all x w ps9) fast_ok9

private lemma level10 (x : V n) (w : ℝ) :
    levelValue x w ps10 = ((13168189440000 : ℕ):ℝ) * evalRows ms10 x w :=
  fast_ok (means_all x w ps10) fast_ok10

private lemma level11 (x : V n) (w : ℝ) :
    levelValue x w ps11 = ((13168189440000 : ℕ):ℝ) * evalRows ms11 x w :=
  fast_ok (means_all x w ps11) fast_ok11

private lemma level12 (x : V n) (w : ℝ) :
    levelValue x w ps12 = ((13168189440000 : ℕ):ℝ) * evalRows ms12 x w :=
  Ranked.bounded_ok (means_all x w ps12) fast_ok12

private lemma level13 (x : V n) (w : ℝ) :
    levelValue x w ps13 = ((13168189440000 : ℕ):ℝ) * evalRows ms13 x w :=
  Ranked.bounded_ok (means_all x w ps13) fast_ok13

private lemma level14 (x : V n) (w : ℝ) :
    levelValue x w ps14 = ((13168189440000 : ℕ):ℝ) * evalRows ms14 x w :=
  Ranked.bounded_ok (means_all x w ps14) sq_ok14

private lemma level15 (x : V n) (w : ℝ) :
    levelValue x w ps15 = ((13168189440000 : ℕ):ℝ) * evalRows ms15 x w :=
  Ranked.bounded_ok (means_all x w ps15) fast_ok15

private lemma level16 (x : V n) (w : ℝ) :
    levelValue x w ps16 = ((13168189440000 : ℕ):ℝ) * evalRows ms16 x w :=
  Ranked.bounded_ok (means_all x w ps16) fast_ok16

private lemma level17 (x : V n) (w : ℝ) :
    levelValue x w ps17 = ((13168189440000 : ℕ):ℝ) * evalRows ms17 x w :=
  Ranked.bounded_ok (means_all x w ps17) fast_ok17

private lemma level18 (x : V n) (w : ℝ) :
    levelValue x w ps18 = ((13168189440000 : ℕ):ℝ) * evalRows ms18 x w :=
  Ranked.bounded_ok (means_all x w ps18) fast_ok18

private lemma level19 (x : V n) (w : ℝ) :
    levelValue x w ps19 = ((13168189440000 : ℕ):ℝ) * evalRows ms19 x w :=
  Ranked.bounded_ok (means_all x w ps19) fast_ok19

private lemma level20 (x : V n) (w : ℝ) :
    levelValue x w ps20 = ((13168189440000 : ℕ):ℝ) * evalRows ms20 x w :=
  Ranked.bounded_ok (means_all x w ps20) fast_ok20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem square_eval (n : ℕ) (x : V n) (w : ℝ) :
    evalRows rows x w = (evalRows hdata x w) ^ 2 := by
  have hin := audit_ok (means_p x w plist) inp_ok
  have hs := all_levels x w
  rw [hin,mul_pow] at hs
  have hz : ((3628800 : ℕ) : ℝ)^2 = ((13168189440000 : ℕ):ℝ) := by norm_num
  rw [hz] at hs
  apply mul_left_cancel₀ (show ((13168189440000 : ℕ):ℝ) ≠ 0 by norm_num)
  rw [hs, byDegree,joined,← List.sum_map_mul_left]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,level0,level1,level2,level3,level4,level5,level6,level7,level8,level9,level10,level11,level12,level13,level14,level15,level16,level17,level18,level19,level20]

theorem h2_ok (f : List ℕ → ℕ → ℤ) (hf : ∀ a b k, List.Perm a b → f a k = f b k) :
    (C3.sq.map (fun t => t.coeff * f t.shape t.p)).sum = Bgp212Simplex.rowsZ f rows :=
  liftRows rows square_eval f hf

end Bgp212.SquareH
end
