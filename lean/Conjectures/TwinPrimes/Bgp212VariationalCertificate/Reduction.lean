import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Bounds
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.CheckI
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Gram

section
namespace Bgp212.B2
namespace Tri

private lemma core_perm_left {a b : List Row} (hp : a.Perm b) (t : List Row) :
    core a t = core b t := by
  unfold core atDigit grams
  exact (List.Perm.map _ (hp.flatMap_right _)).sum_eq

private lemma core_perm_right (t : List Row) {a b : List Row} (hp : a.Perm b) :
    core t a = core t b := by
  unfold core atDigit grams
  apply List.Perm.sum_eq
  apply List.Perm.map
  exact List.Perm.flatMap_left t (fun r _ => hp.flatMap_right (interm r))

private lemma core_right (t a b : List Row) :
    core t (a++b) = core t a + core t b := by
  simp only [core,atDigit,grams,sum_pairs,List.map_append,List.sum_append,List.sum_map_add]

private lemma terms_comm (a b : List Term) : byTerms a b = byTerms b a := by
  rw [byTerms, byTerms,swap_lists]
  refine congrArg List.sum (List.map_congr_left (fun t _ => ?_))
  refine congrArg List.sum (List.map_congr_left (fun u _ => ?_))
  rw [termValue,termValue,gram_comm u.shape t.shape,add_comm (deg u.shape), add_comm u.pow,mul_comm u.coeff]

private lemma core_comm {a b : List Row} (ha : ∀ r ∈ a, Valid r) (hb : ∀ r ∈ b, Valid r) :
    core a b = core b a := by
  rw [core_byTerms a b ha hb,core_byTerms b a hb ha,terms_comm]

private lemma tri_sound {a b : List Row} {v : ℤ} (h : CheckedTri a b v) :
    core a a + 2*core a b = v := by
  let t := grams a a ++ grams a b ++ grams a b
  have hb : 2 * massP t < radix := by
    simp only [t,massP,List.map_append,List.sum_append]
    have hm := h.1
    rw [← mass_grams,← mass_grams,massP,massP] at hm
    omega
  have he : enc t = packedI a a + 2*packedI a b := by
    rw [← enc_grams,← enc_grams]
    simp only [t,enc,List.map_append,List.sum_append]
    ring
  have ht : atDigit 42 t = core a a + 2*core a b := by
    simp only [t,core,atDigit,List.map_append,List.sum_append]
    ring
  rw [← ht,← read42_eq _ hb,he,h.2]

private def Done (a : List Row) (v : ℤ) : Prop :=
  (∀ r ∈ a, Valid r) → core a a = v

private lemma next_block {a b : List Row} {v u : ℤ} (h : CheckedTri a b v)
    (ht : Done b u) : Done (a++b) (v+u) := by
  intro hv
  have ha : ∀ r ∈ a, Valid r := fun r hr => hv r (List.mem_append_left _ hr)
  have hb : ∀ r ∈ b, Valid r := fun r hr => hv r (List.mem_append_right _ hr)
  rw [core_append,core_right,core_right,core_comm hb ha,ht hb,← tri_sound h]
  ring

private lemma done_nil : Done [] 0 := fun _ => rfl

private theorem sorted_perm : d0.Perm data := by decide +kernel
private theorem sum_value : v0 + (v7 + (v14 + (v21 + (v28 + (v35 + (v42 + (v49 + (v56 + (v63 + (v70 + (v77 + (v84 + (v91 + (v98 + (v105 + (v112 + (v119 + (v126 + (v133 + (0)))))))))))))))))))) = ambientNumerator := by decide +kernel
private theorem checked : Done d0 (v0 + (v7 + (v14 + (v21 + (v28 + (v35 + (v42 + (v49 + (v56 + (v63 + (v70 + (v77 + (v84 + (v91 + (v98 + (v105 + (v112 + (v119 + (v126 + (v133 + (0))))))))))))))))))))) :=
  next_block h0.property (next_block h7.property (next_block h14.property (next_block h21.property (next_block h28.property (next_block h35.property (next_block h42.property (next_block h49.property (next_block h56.property (next_block h63.property (next_block h70.property (next_block h77.property (next_block h84.property (next_block h91.property (next_block h98.property (next_block h105.property (next_block h112.property (next_block h119.property (next_block h126.property (next_block h133.property (done_nil))))))))))))))))))))

theorem full_eval : core data data = ambientNumerator := by
  have hv : ∀ a ∈ d0, Valid a := fun a ha => valid_data a (sorted_perm.mem_iff.mp ha)
  rw [← core_perm_left sorted_perm,← core_perm_right d0 sorted_perm,checked hv]
  exact sum_value

end Tri

theorem rawI00 : byTerms corpus.flatten corpus.flatten = ambientNumerator := by
  rw [← input_eq,← core_byTerms data data valid_data valid_data]
  exact Tri.full_eval

end Bgp212.B2
end

section
noncomputable section
namespace Bgp212.B2
open MeasureTheory MonoSym
open Bgp212Simplex (simplex simplex_moment compact_simplex mon mon_cont cell)

lemma weight_eq (d e : ℕ) (h : 45+d+e ≤ 90) :
    ((weight d e : ℕ) : ℝ) / (90 : ℕ).factorial =
    (e.factorial : ℝ) * 1325^(45+d+e) / (45+d+e).factorial := by
  have hh : (45+d+e).factorial ∣ (90:ℕ).factorial := Nat.factorial_dvd_factorial h
  have hp : ((45+d+e).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp' : ((90:ℕ).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold weight
  dsimp only
  rw [show d+e+45=45+d+e by omega,fac_eq,fac_eq,fac_eq,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_div hh hp,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

lemma word_moment {a b : List ℕ} {u v : Fin 45 → ℕ}
    (hu : u ∈ words 45 a) (hv : v ∈ words 45 b)
    (e : ℕ) (hs : 45+(deg a+deg b)+e ≤ 90) :
    (∫ x in simplex 45 1325, value u x * value v x * (1325-total x)^e) =
      (massPair u v : ℝ) * ((weight (deg a + deg b) e : ℝ) / (90:ℕ).factorial) := by
  have he : (fun x => value u x * value v x) = mon (u+v) := by
    ext x
    simp only [mon,value,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  have hd : ∑ i, (u+v) i = deg a + deg b := by
    simp only [Pi.add_apply,Finset.sum_add_distrib,deg_word (mem_words.mp hu),deg_word (mem_words.mp hv)]
  simp_rw [show ∀ x, value u x * value v x = mon (u+v) x from congrFun he,total]
  rw [simplex_moment _ _ _ (by norm_num),hd,weight_eq _ _ hs, massPair,Nat.cast_prod]
  simp only [Pi.add_apply]
  ring

lemma mon_sum (a b : List ℕ) (e : ℕ) (hs : 45+(deg a+deg b)+e ≤ 90) :
    (∫ x in simplex 45 1325, symm a x * symm b x * (1325-total x)^e) =
      (gram a 45 b : ℝ) * ((weight (deg a + deg b) e : ℝ) / (90:ℕ).factorial) := by
  let f := fun (u v : Fin 45 → ℕ) (x : V 45) => value u x * value v x * (1325-total x)^e
  have hc (u v : Fin 45 → ℕ) : Continuous (f u v) :=
    ((mon_cont u).mul (mon_cont v)).mul ((continuous_const.sub total_cont).pow _)
  have h (x : V 45) : symm a x * symm b x * (1325-total x)^e =
      ∑ u ∈ words 45 a, ∑ v ∈ words 45 b, f u v x := by
    rw [symm_words,symm_words]
    simp only [Finset.sum_mul,Finset.mul_sum,f]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [integral_finsetSum _ (fun u _ =>
    (continuous_finsetSum _ (fun v _ => hc u v)).continuousOn.integrableOn_compact
      (compact_simplex 45 1325)),gram,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [integral_finsetSum _ (fun v _ =>
    (hc u v).continuousOn.integrableOn_compact (compact_simplex 45 1325)),inner,
    Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ hv => word_moment hu hv e hs)

lemma term_moment (a b : Term) (ha : deg a.shape+a.pow ≤ 21) (hb : deg b.shape+b.pow ≤ 21) :
    (∫ x in simplex 45 1325, evalU a x * evalU b x) =
      (termValue a b : ℝ) / (90:ℕ).factorial := by
  have h (x : V 45) : evalU a x * evalU b x =
      ((a.coeff:ℝ)*b.coeff) * (symm a.shape x * symm b.shape x * (1325-total x)^(a.pow+b.pow)) := by
    rw [evalU,evalU,pow_add]; ring
  simp_rw [h]
  rw [integral_const_mul,mon_sum _ _ _ (by omega),termValue]
  push_cast
  ring



section
variable {m : ℕ}
lemma evalU_cts (t : Term) : Continuous (evalU (n:=m) t) :=
  (continuous_const.mul ((continuous_const.sub total_cont).pow t.pow)).mul (symm_cont t.shape)
lemma polyU_cts (p : List Term) : Continuous (polyU (n:=m) p) := polyU_cont p

lemma int_prod_add {f g h k : V m → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hk : Continuous k) :
    (∫ x in simplex m 1325, f x * g x + h x * k x) =
    (∫ x in simplex m 1325, f x * g x) + (∫ x in simplex m 1325, h x * k x) :=
  integral_add (f:=fun x => f x * g x) (g:=fun x => h x * k x)
    ((hf.mul hg).continuousOn.integrableOn_compact (compact_simplex m 1325))
    ((hh.mul hk).continuousOn.integrableOn_compact (compact_simplex m 1325))

def TPair (m : ℕ) : Prop := ∀ a b : Term, deg a.shape+a.pow ≤ 21 → deg b.shape+b.pow ≤ 21 →
    (∫ x in simplex m 1325, evalU a x * evalU b x) = (termValue a b : ℝ) / (90:ℕ).factorial

lemma term_poly_moment (ht : TPair m) (a : Term) (bs : List Term) (ha : deg a.shape+a.pow ≤ 21)
    (hb : ∀ b ∈ bs, deg b.shape+b.pow ≤ 21) :
    (∫ x in simplex m 1325, evalU a x * polyU bs x) =
      (((bs.map (termValue a)).sum : ℤ) : ℝ) / (90:ℕ).factorial := by
  induction bs with
  | nil => simp [polyU]
  | cons b bs ih =>
    have he (x : V m) : evalU a x * polyU (b::bs) x = evalU a x * evalU b x + evalU a x * polyU bs x :=
      mul_add _ _ _
    simp_rw [he]
    rw [int_prod_add (evalU_cts a) (evalU_cts b) (evalU_cts a) (polyU_cts bs),ht _ _ ha (hb b (by simp)),ih (fun t ht => hb t (by simp [ht])),
        List.map_cons,List.sum_cons,Int.cast_add,add_div]

lemma poly_moment (ht : TPair m) (as bs : List Term) (ha : ∀ a ∈ as, deg a.shape+a.pow ≤ 21)
    (hb : ∀ b ∈ bs, deg b.shape+b.pow ≤ 21) :
    (∫ x in simplex m 1325, polyU as x * polyU bs x) =
      (byTerms as bs : ℝ) / (90:ℕ).factorial := by
  induction as with
  | nil => simp [polyU,byTerms]
  | cons a as ih =>
    have he (x : V m) : polyU (a::as) x * polyU bs x = evalU a x * polyU bs x + polyU as x * polyU bs x := add_mul _ _ _
    simp_rw [he]
    rw [int_prod_add (evalU_cts a) (polyU_cts bs) (polyU_cts as) (polyU_cts bs),term_poly_moment ht _ _ (ha a (by simp)) hb,ih (fun t ht => ha t (by simp [ht]))]
    simp only [byTerms, List.map_cons,List.sum_cons,Int.cast_add,add_div]

end
lemma deg_corpus : ∀ a ∈ corpus.flatten, deg a.shape+a.pow ≤ 21 := by
  rw [← input_eq]
  intro a ha
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  exact (valid_data r hr).2.2 t ht

theorem unitI00 :
    unitI (blocksU corpus) (head 45 0) (tail 45 0 0) = (ambientNumerator : ℝ) / (90:ℕ).factorial := by
  have h0 : head 45 0 = ∅ := by ext i; simp [head]
  have ht : tail 45 0 0 = ∅ := by simp [tail]
  have hc : cell (∅ : FinMask212 45) (H 0) (roomU (n:=45) ∅ ∅) = simplex 45 1325 := by
    ext x; simp [cell,H,L,cap,mass,roomU]
  have hs : shiftU (∅ : FinMask212 45) ∅ = 0 := by ext i; simp [shiftU]
  have he (x : V 45) : blocksU corpus x = polyU corpus.flatten x := by
    simp only [blocksU,polyU,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
  rw [unitI,h0,ht,Finset.card_empty,hc]
  simp_rw [hs,add_zero,he,sq]
  rw [poly_moment (m:=45) term_moment _ _ deg_corpus deg_corpus,rawI00]


theorem ithI00 : ithI 0 0 = ambientNumerator := by
  have h := ithI_eval (a:=0) (by decide) 0
  have hf : ((90:ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [unitI00,f90,mul_div_cancel₀ _ hf] at h
  exact_mod_cast h

end Bgp212.B2
end
end

section
noncomputable section
namespace Bgp212.B2
open MeasureTheory MonoSym
open Bgp212Simplex (simplex simplex_moment compact_simplex mon mon_cont cell)

lemma hWeight_eq (d e : ℕ) (h : 44+d+e ≤ 90) :
    ((hWeight d e : ℕ) : ℝ) / (90 : ℕ).factorial =
    ∑ j ∈ Finset.range (e+1), (80^(e-j)*(e.choose j:ℝ)) *
      ((j.factorial : ℝ) * 1245^(44+d+j) / (44+d+j).factorial) := by
  unfold hWeight
  rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hh : (44+d+j).factorial ∣ (90:ℕ).factorial := Nat.factorial_dvd_factorial (by omega)
  have hp : ((44+d+j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp' : ((90:ℕ).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [fastChoose,← Nat.choose_eq_descFactorial_div_factorial,fac_eq,Nat.cast_mul,
    Nat.cast_div hh hp,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  <;> ring

lemma hWord_moment {a b : List ℕ} {u v : Fin 44 → ℕ}
    (hu : u ∈ words 44 a) (hv : v ∈ words 44 b)
    (e : ℕ) (hs : 44+(deg a+deg b)+e ≤ 90) :
    (∫ x in simplex 44 1245, value u x * value v x * (1325-total x)^e) =
      (massPair u v : ℝ) * ((hWeight (deg a + deg b) e : ℝ) / (90:ℕ).factorial) := by
  have he : (fun x => value u x * value v x) = mon (u+v) := by
    ext x
    simp only [mon,value,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  have hd : ∑ i, (u+v) i = deg a + deg b := by
    simp only [Pi.add_apply,Finset.sum_add_distrib,deg_word (mem_words.mp hu),deg_word (mem_words.mp hv)]
  let f := fun (j : ℕ) (x : V 44) => (80^(e-j)*(e.choose j:ℝ)) * (mon (u+v) x * (1245-total x)^j)
  have hf (j : ℕ) : Continuous (f j) := continuous_const.mul
    ((mon_cont _).mul ((continuous_const.sub total_cont).pow _))
  have hw (x : V 44) : value u x * value v x * (1325-total x)^e =
      ∑ j ∈ Finset.range (e+1), f j x := by
    rw [show 1325-total x = (1245-total x)+80 by ring,
      show value u x * value v x = mon (u+v) x from congrFun he x,add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    ring
  simp_rw [hw]
  rw [integral_finsetSum _ (fun j _ => (hf j).continuousOn.integrableOn_compact
      (compact_simplex 44 1245)),hWeight_eq _ _ hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [f,total]
  rw [integral_const_mul,simplex_moment _ _ _ (by norm_num),hd,massPair,Nat.cast_prod]
  simp only [Pi.add_apply]
  ring

lemma hMon_sum (a b : List ℕ) (e : ℕ) (hs : 44+(deg a+deg b)+e ≤ 90) :
    (∫ x in simplex 44 1245, symm a x * symm b x * (1325-total x)^e) =
      (gram a 44 b : ℝ) * ((hWeight (deg a + deg b) e : ℝ) / (90:ℕ).factorial) := by
  let f := fun (u v : Fin 44 → ℕ) (x : V 44) => value u x * value v x * (1325-total x)^e
  have hc (u v : Fin 44 → ℕ) : Continuous (f u v) :=
    ((mon_cont u).mul (mon_cont v)).mul ((continuous_const.sub total_cont).pow _)
  have h (x : V 44) : symm a x * symm b x * (1325-total x)^e =
      ∑ u ∈ words 44 a, ∑ v ∈ words 44 b, f u v x := by
    rw [symm_words,symm_words]
    simp only [Finset.sum_mul,Finset.mul_sum,f]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [integral_finsetSum _ (fun u _ =>
    (continuous_finsetSum _ (fun v _ => hc u v)).continuousOn.integrableOn_compact
      (compact_simplex 44 1245)),gram,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [integral_finsetSum _ (fun v _ =>
    (hc u v).continuousOn.integrableOn_compact (compact_simplex 44 1245)),inner,
    Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ hv => hWord_moment hu hv e hs)

lemma hTerm_moment (a b : Term) (ha : deg a.shape+a.pow ≤ 22) (hb : deg b.shape+b.pow ≤ 22) :
    (∫ x in simplex 44 1245, evalU a x * evalU b x) =
      (hTermValue a b : ℝ) / (90:ℕ).factorial := by
  have h (x : V 44) : evalU a x * evalU b x =
      ((a.coeff:ℝ)*b.coeff) * (symm a.shape x * symm b.shape x * (1325-total x)^(a.pow+b.pow)) := by
    rw [evalU,evalU,pow_add]; ring
  simp_rw [h]
  rw [integral_const_mul,hMon_sum _ _ _ (by omega),hTermValue]
  push_cast
  ring



section
variable {m : ℕ}
lemma h_int_prod_add {f g h k : V m → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hk : Continuous k) :
    (∫ x in simplex m 1245, f x * g x + h x * k x) =
    (∫ x in simplex m 1245, f x * g x) + (∫ x in simplex m 1245, h x * k x) :=
  integral_add (f:=fun x => f x * g x) (g:=fun x => h x * k x)
    ((hf.mul hg).continuousOn.integrableOn_compact (compact_simplex m 1245))
    ((hh.mul hk).continuousOn.integrableOn_compact (compact_simplex m 1245))

def HTPair (m : ℕ) : Prop := ∀ a b : Term, deg a.shape+a.pow ≤ 22 → deg b.shape+b.pow ≤ 22 →
    (∫ x in simplex m 1245, evalU a x * evalU b x) = (hTermValue a b : ℝ) / (90:ℕ).factorial

lemma hTermPoly_moment (ht : HTPair m) (a : Term) (bs : List Term) (ha : deg a.shape+a.pow ≤ 22)
    (hb : ∀ b ∈ bs, deg b.shape+b.pow ≤ 22) :
    (∫ x in simplex m 1245, evalU a x * polyU bs x) =
      (((bs.map (hTermValue a)).sum : ℤ) : ℝ) / (90:ℕ).factorial := by
  induction bs with
  | nil => simp [polyU]
  | cons b bs ih =>
    have he (x : V m) : evalU a x * polyU (b::bs) x = evalU a x * evalU b x + evalU a x * polyU bs x :=
      mul_add _ _ _
    simp_rw [he]
    rw [h_int_prod_add (evalU_cts a) (evalU_cts b) (evalU_cts a) (polyU_cts bs),ht _ _ ha (hb b (by simp)),ih (fun t ht => hb t (by simp [ht])),
        List.map_cons,List.sum_cons,Int.cast_add,add_div]

lemma hPoly_moment (ht : HTPair m) (as bs : List Term) (ha : ∀ a ∈ as, deg a.shape+a.pow ≤ 22)
    (hb : ∀ b ∈ bs, deg b.shape+b.pow ≤ 22) :
    (∫ x in simplex m 1245, polyU as x * polyU bs x) =
      (hByTerms as bs : ℝ) / (90:ℕ).factorial := by
  induction as with
  | nil => simp [polyU,hByTerms]
  | cons a as ih =>
    have he (x : V m) : polyU (a::as) x * polyU bs x = evalU a x * polyU bs x + polyU as x * polyU bs x := add_mul _ _ _
    simp_rw [he]
    rw [h_int_prod_add (evalU_cts a) (polyU_cts bs) (polyU_cts as) (polyU_cts bs),hTermPoly_moment ht _ _ (ha a (by simp)) hb,ih (fun t ht => ha t (by simp [ht]))]
    simp only [hByTerms, List.map_cons,List.sum_cons,Int.cast_add,add_div]

end
lemma deg_hdata : ∀ a ∈ hdata.flatMap expand, deg a.shape+a.pow ≤ 22 := by
  intro a ha
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  exact (h_valid r hr).2.2 t ht

theorem free_moment :
    (∫ x in simplex 44 1245, (polyU (hdata.flatMap expand) x)^2) =
      (hByTerms (hdata.flatMap expand) (hdata.flatMap expand) : ℝ) / (90:ℕ).factorial := by
  simp_rw [sq]
  exact hPoly_moment (m:=44) hTerm_moment _ _ deg_hdata deg_hdata

end Bgp212.B2
end
end

section
noncomputable section
namespace Bgp212.B2.L0
open MeasureTheory MonoSym
open Bgp212Simplex (simplex simplex_moment compact_simplex mon mon_cont cell)

lemma hWeight_eq (d e : ℕ) (h : 45+d+e ≤ 90) :
    ((hWeight d e : ℕ) : ℝ) / (90 : ℕ).factorial =
    ∑ j ∈ Finset.range (e+1), (777^(e-j)*(e.choose j:ℝ)) *
      (((j+1).factorial : ℝ) * 548^(45+d+j) / (45+d+j).factorial) := by
  unfold hWeight
  rw [← List.sum_toFinset _ (List.nodup_range),List.toFinset_range,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hh : (45+d+j).factorial ∣ (90:ℕ).factorial := Nat.factorial_dvd_factorial (by omega)
  have hp : ((45+d+j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp' : ((90:ℕ).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [fastChoose,← Nat.choose_eq_descFactorial_div_factorial,fac_eq,Nat.cast_mul,
    Nat.cast_div hh hp,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

lemma hWord_moment {a b : List ℕ} {u v : Fin 44 → ℕ}
    (hu : u ∈ words 44 a) (hv : v ∈ words 44 b)
    (e : ℕ) (hs : 45+(deg a+deg b)+e ≤ 90) :
    (∫ x in simplex 44 548, value u x * value v x * (1325-total x)^e * (548-total x)) =
      (massPair u v : ℝ) * ((hWeight (deg a + deg b) e : ℝ) / (90:ℕ).factorial) := by
  have he : (fun x => value u x * value v x) = mon (u+v) := by
    ext x
    simp only [mon,value,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  have hd : ∑ i, (u+v) i = deg a + deg b := by
    simp only [Pi.add_apply,Finset.sum_add_distrib,deg_word (mem_words.mp hu),deg_word (mem_words.mp hv)]
  let f := fun (j : ℕ) (x : V 44) => (777^(e-j)*(e.choose j:ℝ)) * (mon (u+v) x * (548-total x)^(j+1))
  have hf (j : ℕ) : Continuous (f j) := continuous_const.mul
    ((mon_cont _).mul ((continuous_const.sub total_cont).pow (j+1)))
  have hw (x : V 44) : value u x * value v x * (1325-total x)^e * (548-total x) =
      ∑ j ∈ Finset.range (e+1), f j x := by
    rw [show 1325-total x = (548-total x)+777 by ring,
      show value u x * value v x = mon (u+v) x from congrFun he x,add_pow,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    ring
  simp_rw [hw]
  rw [integral_finsetSum _ (fun j _ => (hf j).continuousOn.integrableOn_compact
      (compact_simplex 44 548)),hWeight_eq _ _ hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [f,total]
  rw [integral_const_mul,simplex_moment _ _ _ (by norm_num),hd, show 44+(deg a+deg b)+(j+1) = 45+(deg a+deg b)+j by omega, massPair,Nat.cast_prod]
  simp only [Pi.add_apply]
  ring

lemma hMon_sum (a b : List ℕ) (e : ℕ) (hs : 45+(deg a+deg b)+e ≤ 90) :
    (∫ x in simplex 44 548, symm a x * symm b x * (1325-total x)^e * (548-total x)) =
      (gram a 44 b : ℝ) * ((hWeight (deg a + deg b) e : ℝ) / (90:ℕ).factorial) := by
  let f := fun (u v : Fin 44 → ℕ) (x : V 44) => value u x * value v x * (1325-total x)^e * (548-total x)
  have hc (u v : Fin 44 → ℕ) : Continuous (f u v) :=
    (((mon_cont u).mul (mon_cont v)).mul ((continuous_const.sub total_cont).pow _)).mul (continuous_const.sub total_cont)
  have h (x : V 44) : symm a x * symm b x * (1325-total x)^e * (548-total x) =
      ∑ u ∈ words 44 a, ∑ v ∈ words 44 b, f u v x := by
    rw [symm_words,symm_words]
    simp only [Finset.sum_mul,Finset.mul_sum,f]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [integral_finsetSum _ (fun u _ =>
    (continuous_finsetSum _ (fun v _ => hc u v)).continuousOn.integrableOn_compact
      (compact_simplex 44 548)),gram,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [integral_finsetSum _ (fun v _ =>
    (hc u v).continuousOn.integrableOn_compact (compact_simplex 44 548)),inner,
    Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ hv => hWord_moment hu hv e hs)

lemma hTerm_moment (a b : Term) (ha : deg a.shape+a.pow ≤ 22) (hb : deg b.shape+b.pow ≤ 22) :
    (∫ x in simplex 44 548, evalU a x * evalU b x * (548-total x)) =
      (hTermValue a b : ℝ) / (90:ℕ).factorial := by
  have h (x : V 44) : evalU a x * evalU b x * (548-total x) =
      ((a.coeff:ℝ)*b.coeff) * (symm a.shape x * symm b.shape x * (1325-total x)^(a.pow+b.pow) * (548-total x)) := by
    rw [evalU,evalU,pow_add]; ring
  simp_rw [h]
  rw [integral_const_mul,hMon_sum _ _ _ (by omega),hTermValue]
  push_cast
  ring



section
variable {m : ℕ}
lemma h_int_prod_add {f g h k : V m → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hk : Continuous k) :
    (∫ x in simplex m 548, f x * g x * (548-total x) + h x * k x * (548-total x)) =
    (∫ x in simplex m 548, f x * g x * (548-total x)) + (∫ x in simplex m 548, h x * k x * (548-total x)) :=
  integral_add (f:=fun x => f x * g x * (548-total x)) (g:=fun x => h x * k x * (548-total x))
    (((hf.mul hg).mul (continuous_const.sub total_cont)).continuousOn.integrableOn_compact (compact_simplex m 548))
    (((hh.mul hk).mul (continuous_const.sub total_cont)).continuousOn.integrableOn_compact (compact_simplex m 548))

def HTPair (m : ℕ) : Prop := ∀ a b : Term, deg a.shape+a.pow ≤ 22 → deg b.shape+b.pow ≤ 22 →
    (∫ x in simplex m 548, evalU a x * evalU b x * (548-total x)) = (hTermValue a b : ℝ) / (90:ℕ).factorial

lemma hTermPoly_moment (ht : HTPair m) (a : Term) (bs : List Term) (ha : deg a.shape+a.pow ≤ 22)
    (hb : ∀ b ∈ bs, deg b.shape+b.pow ≤ 22) :
    (∫ x in simplex m 548, evalU a x * polyU bs x * (548-total x)) =
      (((bs.map (hTermValue a)).sum : ℤ) : ℝ) / (90:ℕ).factorial := by
  induction bs with
  | nil => simp [polyU]
  | cons b bs ih =>
    have he (x : V m) : evalU a x * polyU (b::bs) x * (548-total x) = evalU a x * evalU b x * (548-total x) + evalU a x * polyU bs x * (548-total x) :=
      by simp only [polyU,List.map_cons,List.sum_cons,mul_add,add_mul]
    simp_rw [he]
    rw [h_int_prod_add (evalU_cts a) (evalU_cts b) (evalU_cts a) (polyU_cts bs),ht _ _ ha (hb b (by simp)),ih (fun t ht => hb t (by simp [ht])),
        List.map_cons,List.sum_cons,Int.cast_add,add_div]

lemma hPoly_moment (ht : HTPair m) (as bs : List Term) (ha : ∀ a ∈ as, deg a.shape+a.pow ≤ 22)
    (hb : ∀ b ∈ bs, deg b.shape+b.pow ≤ 22) :
    (∫ x in simplex m 548, polyU as x * polyU bs x * (548-total x)) =
      (hByTerms as bs : ℝ) / (90:ℕ).factorial := by
  induction as with
  | nil => simp [polyU,hByTerms]
  | cons a as ih =>
    have he (x : V m) : polyU (a::as) x * polyU bs x * (548-total x) = evalU a x * polyU bs x * (548-total x) + polyU as x * polyU bs x * (548-total x) :=
      by simp only [polyU,List.map_cons,List.sum_cons,add_mul]
    simp_rw [he]
    rw [h_int_prod_add (evalU_cts a) (polyU_cts bs) (polyU_cts as) (polyU_cts bs),hTermPoly_moment ht _ _ (ha a (by simp)) hb,ih (fun t ht => ha t (by simp [ht]))]
    simp only [hByTerms, List.map_cons,List.sum_cons,Int.cast_add,add_div]

end
theorem free_moment :
    (∫ x in simplex 44 548, (polyU (hdata.flatMap expand) x)^2 * (548-total x)) =
      (hByTerms (hdata.flatMap expand) (hdata.flatMap expand) : ℝ) / (90:ℕ).factorial := by
  simp_rw [sq]
  exact hPoly_moment (m:=44) hTerm_moment _ _ deg_hdata deg_hdata

end Bgp212.B2.L0
end
end

section
noncomputable section
namespace Bgp212.B2
open MeasureTheory Set
open Bgp212Simplex (simplex cell)
open scoped Pointwise

lemma free_scaled (P : V (44+1) → ℝ) (x : V 44) :
    freeQ P x = (5000 : ℝ)⁻¹ *
      ∫ y in (0:ℝ)..(1325-total ((5000:ℝ) • x)), rescale P (append ((5000:ℝ) • x) y) := by
  have h (y : ℝ) : P (append x y) =
      rescale P (append ((5000:ℝ) • x) (5000*y)) := by rw [scale_append,rescale_eval]
  have hu : 1325-total ((5000:ℝ) • x) = 5000*(top-total x) := by
    rw [scale_total,top]; ring
  rw [freeQ,hu]
  simp_rw [h]
  have hi := intervalIntegral.integral_comp_mul_left (a:=0) (b:=top-total x)
    (fun y => rescale P (append ((5000:ℝ) • x) y)) (by norm_num : (5000 : ℝ) ≠ 0)
  simpa only [mul_zero,smul_eq_mul] using hi

lemma free_poly (x : V 44) :
    polyU (hdata.flatMap expand) x =
    D * ∫ y in (0:ℝ)..(1325-total x), rescale witnessP (append x y) := by
  rw [h_run,compilePoly_correct .full _ corpus_all x _ _ rfl,rescale_witness]
  simp_rw [stop,polyU_flatten]

lemma freeQ_eq (x : V 44) :
    freeQ witnessP x = polyU (hdata.flatMap expand) ((5000:ℝ) • x) / ((D : ℝ)*5000) := by
  rw [free_scaled,free_poly]
  have hd : (D:ℝ) ≠ 0 := by norm_num [D]
  field_simp

lemma base_scale (n : ℕ) : (5000:ℝ) • base n = simplex n 1245 := by
  have h : ∀ r : ℝ, cell (∅ : FinMask212 n) 0 r = simplex n r := by
    intro r; ext; simp [cell,mass]
  rw [base,← h marginal,scale_cell,mul_zero,h]
  norm_num [marginal]

lemma free_integral :
    Jfree witnessP =
    (hByTerms (hdata.flatMap expand) (hdata.flatMap expand) : ℝ) /
      (((90:ℕ).factorial : ℝ) * (D:ℝ)^2 * 5000^46) := by
  let f := fun x : V 44 => (polyU (hdata.flatMap expand) x)^2
  have hf := Measure.setIntegral_comp_smul_of_pos volume f (base 44)
    (by norm_num : (0:ℝ) < 5000)
  rw [base_scale,smul_eq_mul,Module.finrank_pi,Fintype.card_fin] at hf
  rw [Jfree]
  simp_rw [freeQ_eq,div_pow]
  rw [integral_div]
  change (∫ x in base 44, f ((5000:ℝ) • x)) / _ = _
  rw [hf]
  change (5000^44:ℝ)⁻¹ * (∫ x in simplex 44 1245, (polyU (hdata.flatMap expand) x)^2) / _ = _
  rw [free_moment]
  have hd : (D:ℝ) ≠ 0 := by norm_num [D]
  have hn : ((90:ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  <;> ring


end Bgp212.B2
end
end

section
noncomputable section
namespace Bgp212.B2
open MeasureTheory
open MonoSym
open Bgp212Simplex (simplex compact_simplex)

def Hterms : List Term := hdata.flatMap expand
def Hsq := deltaI Hterms

theorem Hterms_degree : ∀ a ∈ Hterms, Bgp212.deg a.shape + a.pow ≤ 22 := by
  intro a ha
  have h := deg_hdata a ha
  have he (l : List ℕ) : Bgp212.deg l = deg l := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [Bgp212.deg,deg,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
  rwa [he]

theorem pol_compact (s t : FinMask212 44) (hst : Disjoint s t) (x : V 44) :
    C3.pol s t x = (polyU Hterms (x+shiftU s t))^2 := by
  rw [C3.pol,C3.sq,deltaV,triEval,run_square,Hterms,h_run,slack_value hst]

lemma hsq_degree (a : BiTerm) (ha : a ∈ Hsq) : 44 + a.degree + 1 ≤ 90 := by
  rw [Hsq,deltaI,square,times] at ha
  obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp ha
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hh
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
  have hd' := Bgp212.deg_mmul (Finset.mem_toList.mp hd)
  have h₁ := Hterms_degree b hb
  have h₂ := Hterms_degree c hc
  simp only [BiTerm.degree,asBi] at hd' ⊢
  omega

theorem weighted_compact (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ)
    (hst : Disjoint s t) :
    C3.weighted s t u d C m Z C3.sq = C3.weighted s t u d C m Z Hsq := by
  apply Int.cast_injective (α:=ℝ)
  rw [C3.term_weighted,C3.weighted_eval (by decide) _ _ _ _ _ _ _ _ hsq_degree]
  simp_rw [pol_compact _ _ hst,Hsq,deltaI_correct Hterms hst]

def localDensity (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ) : Density :=
  fun a p _ => ∑ x ∈ words 44 a, C3.linZ s t u d C m Z x p

theorem packed_weighted {b i : ℕ} {l r w : Bi} {z : ℤ}
    {a c : List ℕ} (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ)
    (hl : ∀ x ∈ l, x.shape=a) (hr : ∀ y ∈ r, y.shape=c)
    (hw : ∀ x ∈ l, ∀ y ∈ r, linear2 x y w =
      merged (localDensity s t u d C m Z) a c (x.p+y.p) (x.q+y.q))
    (h : triCheck b i l r w z) :
    C3.weighted s t u d C m Z (times l r) = z :=
  check_fold (localDensity s t u d C m Z) hl hr hw h

namespace L0
lemma zero_row_eval :
    (lowerCellZ ∅ ∅ : ℝ) =
      (hByTerms (hdata.flatMap expand) (hdata.flatMap expand) : ℝ) := by
  let f := fun x : V 44 => (polyU Hterms x)^2 * (548-total x)
  have hs : shiftU (n:=44) ∅ ∅ = 0 := by ext i; simp [shiftU]
  have hp (x : V 44) (hx : x ∈ simplex 44 1245) :
      C3.price ∅ ∅ x * C3.pol ∅ ∅ x = (simplex 44 548).indicator f x := by
    rw [pol_compact _ _ (by simp),hs,add_zero]
    have hm : x ∈ simplex 44 548 ↔ total x ≤ 548 := by
      exact ⟨fun h => h.2,fun h => ⟨hx.1,h⟩⟩
    norm_num [C3.price,mass,H,L,cap,vSlack,wSlack,roomU]
    by_cases h : total x ≤ 548
    · rw [Set.indicator_of_mem (hm.mpr h)]
      unfold f
      rw [min_eq_right (by linarith)]
      ring
    · rw [Set.indicator_of_notMem (mt hm.mp h),min_eq_left (by linarith)]
      ring
  have hsub : simplex 44 548 ⊆ simplex 44 1245 :=
    fun x hx => ⟨hx.1,hx.2.trans (by norm_num)⟩
  have hm : C3.domain ∅ ∅ = simplex 44 1245 := by norm_num [C3.domain,roomU]
  have he := setIntegral_congr_fun (μ:=volume) (compact_simplex 44 1245).measurableSet hp
  rw [lowerCellZ_integral,hm,he,setIntegral_indicator (compact_simplex 44 548).measurableSet,
    Set.inter_eq_self_of_subset_right hsub]
  have hf : (∫ x in simplex 44 548, f x) =
      (hByTerms (hdata.flatMap expand) (hdata.flatMap expand) : ℝ) / f90 := free_moment
  rw [hf,mul_div_cancel₀ _ (by unfold f90; positivity)]
end L0




end Bgp212.B2
end
end

section
noncomputable section
namespace Bgp212
open MeasureTheory Set
def rowZ (a b : ℕ) : ℤ := lowerCellZ (head 44 a) (tail 44 a b)
def targetZ (a b : ℕ) : ℤ :=
  match a,b with
  | 0,0 => 893786343361175169700921698981515933626553341391959580018827849708529447450646571056146036235002501792197269517426656344048926480607864829141704165745641291927456694628450193102074919133421553605550879359572364196677478876827361642373894210509896886643528872861034488338095814712147762749064732243632956476282031937607629639005021265391709056069930864869228369397625108775561703944328145466547360721836055623368704000
  | 1,0 => 253093994258512350144565065598320994049299988995558219226448081340571538797639497068033238171548931950715738295491847187100476145761568512442607872261232588406025554892029430011410171528911394001785096423653197434768605519246151554948952404852220566197360567805483875581978799153258618289622377313243910789427564815504796846589820927586583404398556095873342970430998306146518691914249883850131363085485189460131840000
  | 1,1 => 1160749378139153913988850243408367182511570141674510665038653332988550774195201649156626459156512906561710384099610451451665057680982636694510752913619124278553157912145728752211703834195630558091845864714777474113774764175599836383715155899711146911244515738446628262511451891477458360997100529522078602036303054566786908865004387856844510818166037087847095824221084787807615020052948411042995891039869211770880000
  | 1,2 => 1367638960267969644749593487234163344583917040797918340206196693869060954814009461874104754838190516423352566214387974819566680904160510905847307861149739836157104799952756787236357181185573178115842912904557686294850166120344516737059403054734161837678342373561849707739087090571337027106425432759489509808677201725774934671091150622969364819618555588099420058888546077744859558580837629671686674654282383360000
  | 2,0 => 8445312270838367129749029637467333040500632623592128700619603627704086976580998833085146626437858257742234658124788802694565948557184897563613809579084720811868544349779680668711375882810736087712076436277355237641536057122693797534775308266965827948036422327461141238605689238913149283195959707471546685363235854404157146624718436464528105709492162913478368644207811379016416145980241264761440185372631346708480000
  | 3,0 => 388584555432621780248664437727005944175198347973375015735795565725313316396578001035244448719567777661059691418681933566248406383239694171989572476158494590565445343126042720075923259731743651562391883004732271331842890914704538013541220027408960761101729791352429705448548684099390391216475231755784467238860581506673186382912155662010054386528763881089568391038659240217422523186833466436936871370551399022592000
  | 4,0 => 15974447999990200292516837219248283897624944321873652736475994467583634974271775658051615486605701825062365153296107495610586113435308433705268863742047498922878340409645859420680450661535863915007294043725836736405937829375140436940516284261787190823793989050144954319887085514632384907292119448426335212452210537103107274283637445956726879221166040844042873557257427311220751323618540581767024045489536368640000
  | 5,0 => 543038032011935544304246218087978463078662435552454952973551128888369169867559465354970045440057713424640644709117007025510515637794690531192054652086458884163540896208807450315155243739501960868557229020712113616730501568700306452166672866970498643755579617347994000758119477994910800207155565950253479937754720218482898043646581275864948457821608486498764291947721863362369918994434525521276563129794297856000
  | 6,0 => 10615236557102296067058053043912429110053461759094787557253779438013684224294353166131153957092661649345751942576791851814340989092067849113377295958655051861724960944167709258660245348032094657747807634993624344602032175774183585543827969935309314146022393163788107344810762479659240048654062833895459259325100431043335839987115210935018063046403311729370012545837888168302572340594073377032352409436815360000
  | 7,0 => 166671189949502852775417780478022800695599692235850623566488473660213960636982596275093441259311658712711909222840394542456329251410546643583530048506078771211455268869709798377744930414882793303633162179548583202334825978008905553562122942868447791000298677791336785401434149100341544847402100893353955610353126811964343578810598039782393752007086038892627330933668613990759760607113131651687073693302784000
  | 8,0 => 621598507906096137625322333021849918068214503042004424544030183319285673232678066746969513929341957280698089468896512366384141539057709368994723567461061823119588094693728178340345559032462243796498457572354344783600414926701175712332410085117835918215840677324917345618227463068098427597819342826619713384846064688813175365699113627188411440703072803585175185989227218515126134857616513680436803665920000000
  | _,_ => 0

def charge (f : ℕ → ℕ → ℤ) : ℤ :=
  f 0 0 + 44*(f 1 0 - 43*f 1 1 + 903*f 1 2) +
  946 * f 2 0 +
  13244 * f 3 0 +
  135751 * f 4 0 +
  1086008 * f 5 0 +
  7059052 * f 6 0 +
  38320568 * f 7 0 +
  177232627 * f 8 0
def denLoss : ℝ := f90 * (D:ℝ)^2 * 5000^47
def denFree : ℝ := f90 * (D:ℝ)^2 * 5000^46
lemma charge_eq (f : ℕ → ℕ → ℤ) (d : ℝ) :
    tariff 44 (fun a b => (f a b : ℝ)/d) = (charge f : ℝ)/d := by
  have h44_0 : (Nat.choose 44 0) = 1 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h44_1 : (Nat.choose 44 1) = 44 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h44_2 : (Nat.choose 44 2) = 946 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h44_3 : (Nat.choose 44 3) = 13244 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h44_4 : (Nat.choose 44 4) = 135751 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h44_5 : (Nat.choose 44 5) = 1086008 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h44_6 : (Nat.choose 44 6) = 7059052 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h44_7 : (Nat.choose 44 7) = 38320568 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h44_8 : (Nat.choose 44 8) = 177232627 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h43_1 : (Nat.choose 43 1) = 43 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have h43_2 : (Nat.choose 43 2) = 903 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  norm_num only [tariff,Finset.sum_range_succ,Finset.sum_range_zero,charge,
    Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd, ite_true,ite_false,h44_0,h44_1,h44_2,h44_3,h44_4,h44_5,h44_6,h44_7,h44_8,h43_1,h43_2]
  push_cast
  ring

lemma Ifree_eval : Ifree witnessP = (ambientNumerator : ℝ)/(f90 * 5000^45) := by
  have hh : head (44+1) 0 = ∅ := by simp [head]
  have ht : tail (44+1) 0 0 = ∅ := by simp [tail]
  have hc : Ifree witnessP = cellI witnessP 0 0 := by
    unfold Ifree cellI item moment
    rw [hh,ht,setIntegral_congr_set (Bgp212Simplex.strata_ae
      (D:=univ) (W:=top) (.inl ⟨rfl,rfl⟩) ∅ ∅)]
    simp [ambient,Bgp212Simplex.simplex,Bgp212Simplex.shift,mass,total,cap]
  rw [hc,scaled_I,rescale_witness]
  have hu : unitI (blocksU corpus) (head (44+1) 0) (tail (44+1) 0 0) =
      (ambientNumerator : ℝ) / f90 := B2.unitI00
  rw [hu,div_mul_eq_div_div]
  change (5000^45:ℝ)⁻¹ * _ = _
  ring

lemma pick_eval : pick witnessP = fun a b => (rowZ a b : ℝ)/denLoss := by
  funext a b
  exact lossCell_eval_all _ _ (head_disj ..)

theorem energy_certificate (hj : Jfree witnessP = (JfreeZ:ℝ) / denFree)
    (hz : 5000^2 * (D:ℤ)^2 * ambientNumerator < 45 * (5000 * JfreeZ - charge rowZ)) :
    I witnessP < 45 * M witnessP := by
  have hq := lower_tariff witnessP_cont witnessP_symm
  rw [hj,pick_eval,charge_eq,Ifree_eval,show (((44:ℕ):ℝ)+1)=45 by norm_num] at hq
  have hn : f90 ≠ 0 := by unfold f90; positivity
  have hd : (D:ℝ) ≠ 0 := by norm_num [D]
  have hp : 0 < denLoss := by unfold denLoss f90 D; positivity
  have hu : 0 < (45 * (5000 * (JfreeZ:ℝ) - (charge rowZ:ℝ)) -
      5000^2*(D:ℝ)^2 * (ambientNumerator:ℝ)) / denLoss := by
    apply div_pos _ hp
    rw [sub_pos]
    exact_mod_cast hz
  have he : 45 * ((JfreeZ:ℝ) / denFree - (charge rowZ:ℝ) / denLoss) -
      (ambientNumerator:ℝ) / (f90 * 5000^45) =
      (45 * (5000 * (JfreeZ:ℝ) - (charge rowZ:ℝ)) -
        5000^2*(D:ℝ)^2 * (ambientNumerator:ℝ)) / denLoss := by
    unfold denLoss denFree
    field_simp
  rw [he] at hq
  exact sub_pos.mp (hu.trans_le hq)

theorem target_positive :
    5000^2 * (D:ℤ)^2 * ambientNumerator < 45 * (5000 * JfreeZ - charge targetZ) := by decide +kernel

theorem charge_checked
    (h0 : rowZ 0 0 = targetZ 0 0)
    (hs : ∀ a, 1 ≤ a → a ≤ 8 → rowZ a 0 = targetZ a 0)
    (h1 : rowZ 1 1 = targetZ 1 1)
    (h2 : rowZ 1 2 = targetZ 1 2) : charge rowZ = charge targetZ := by
  rw [charge,charge,h0,h1,h2,hs 1 (by decide) (by decide),
    hs 2 (by decide) (by decide),
    hs 3 (by decide) (by decide),
    hs 4 (by decide) (by decide),
    hs 5 (by decide) (by decide),
    hs 6 (by decide) (by decide),
    hs 7 (by decide) (by decide),
    hs 8 (by decide) (by decide)]





end Bgp212
end
end

section
namespace Bgp212.B2
noncomputable section
open MonoSym

/- A shape-pair contract for the eleven weighted cells. The weights depend on the
   chosen shape pair and on the sum of the two slack powers. -/
abbrev Rule := List ℕ → List ℕ → ℕ → ℤ
def cross (f : Rule) (a b : Row) : ℤ :=
  (a.2.map fun x => (b.2.map fun y => x.2*y.2*f a.1 b.1 (x.1+y.1)).sum).sum
def act (f : Rule) : ℤ :=
  (hdata.map fun a => (hdata.map fun b => cross f a b).sum).sum
def rule (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ) : Rule :=
  fun a b k => merged (localDensity s t u d C m Z) a b k 0

lemma row_to_terms (f : Density) (l r : List Term) :
    ((times (l.map asBi) (r.map asBi)).map (key f)).sum =
      (l.map (fun a => (r.map (fun b => a.coeff * b.coeff *
        merged f a.shape b.shape (a.pow+b.pow) 0)).sum)).sum := by
  rw [times,sum_pairs]
  simp_rw [sum_pairs,map_pair_key]
  simp only [List.map_map,Function.comp_def,asBi,zero_add]

lemma row_expand (f : Rule) (as bs : List Row) :
    ((as.flatMap expand).map (fun a => ((bs.flatMap expand).map (fun b =>
      a.coeff*b.coeff*f a.shape b.shape (a.pow+b.pow))).sum)).sum =
      (as.map fun a => (bs.map fun b => cross f a b).sum).sum := by
  simp_rw [sum_pairs]
  simp only [expand,List.map_map,Function.comp_def,cross]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro a _
  exact swap_lists a.2 bs (fun x b => (b.2.map fun y => x.2*y.2*f a.1 b.1 (x.1+y.1)).sum)

lemma weighted_as_act (s t u : FinMask212 44) (d C : ℤ) (m : FinMask212 44) (Z : ℤ) (hst : Disjoint s t) :
    C3.weighted s t u d C m Z C3.sq = act (rule s t u d C m Z) := by
  rw [weighted_compact _ _ _ _ _ _ _ hst]
  change ((times (Hterms.map asBi) (Hterms.map asBi)).map (key (localDensity s t u d C m Z))).sum = _
  rw [row_to_terms]
  exact row_expand (rule s t u d C m Z) hdata hdata

def lowerRule (s t : FinMask212 44) : Rule :=
  let R := rule s t
  let A := Moments.HZ s.card
  let L := Moments.HZ (s.card+1)
  let B := C3.boundB s t
  fun x y k =>
    let all := R ∅ 80 0 ∅ 5000 x y k
    if s.card < 8 then
      all - R s 80 A ∅ 5000 x y k + ((s.card:ℤ)+1) *
      (R s 82 A Finset.univ (Moments.roomZ s t - 82) x y k -
       R s 82 L s L x y k + R sᶜ 82 B sᶜ B x y k - R ∅ 82 0 sᶜ B x y k)
    else all

lemma sumMapSub {α : Type} (l : List α) (f g : α → ℤ) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

lemma act_add (f g : Rule) :
    act (fun x y k => f x y k + g x y k) = act f + act g := by
  simp only [act,cross,mul_add,List.sum_map_add]
lemma act_sub (f g : Rule) :
    act (fun x y k => f x y k - g x y k) = act f - act g := by
  simp only [act,cross,mul_sub,sumMapSub]
lemma act_mul (n : ℤ) (f : Rule) :
    act (fun x y k => n * f x y k) = n * act f := by
  have hm (x y : ℤ) : x * (n*y) = n * (x*y) := mul_left_comm x n y
  simp only [act,cross,hm,List.sum_map_mul_left]

theorem lower_as_act (s t : FinMask212 44) (hst : Disjoint s t) :
    lowerCellZ s t = act (lowerRule s t) := by
  unfold lowerCellZ lowerRule
  simp only [C3.piecesZ,fun u d C m Z => weighted_as_act s t u d C m Z hst]
  by_cases h : s.card < 8
  · simp only [h,ite_true,act_add,act_sub,act_mul]
  · simp only [h,ite_false]



end
end Bgp212.B2
end

section
noncomputable section
namespace Bgp212

theorem frozen_of_eleven
    (hj : Jfree witnessP = (JfreeZ:ℝ) / denFree)
    (h0 : rowZ 0 0 = targetZ 0 0)
    (hs : ∀ a, 1 ≤ a → a ≤ 8 → rowZ a 0 = targetZ a 0)
    (h1 : rowZ 1 1 = targetZ 1 1)
    (h2 : rowZ 1 2 = targetZ 1 2) : (by
  classical
  exact
    let δ : ℝ := 41 / 2500
    let ε : ℝ := 1 / 125
    let n : ℕ := 1
    let A (i : Fin (n + 1)) : ℝ := (i.val : ℝ) * (53 / 200) - 1 / 125
    let gap212Cap (m : ℕ) : ℝ :=
      if m = 0 then 0
        else if m = 1 then 777 / 5000
        else if m = 2 then 794 / 5000
        else if m = 3 then 875 / 5000
        else if m = 4 then 917 / 5000
        else if m = 5 then 953 / 5000
        else if m = 6 then 983 / 5000
        else if m = 7 then 1016 / 5000
        else if m = 8 then 1042 / 5000
        else if m = 9 then 1063 / 5000
        else 1081 / 5000
    let B (_ : Fin n) (m : ℕ) : ℝ := gap212Cap m
    let large (k : ℕ) (t : Fin k → ℝ) : Finset (Fin k) :=
      {i ∈ Finset.univ | δ < t i}
    let stratum (k : ℕ) (j : Fin n) : Set (Fin k → ℝ) :=
      {t | (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ i, t i) ∈ Set.Ico (A j.castSucc + ε) (A j.succ + ε) ∧
        ∑ i ∈ large k t, t i ≤ B j (large k t).card}
    let T (k : ℕ) : Set (Fin k → ℝ) :=
      ⋃ j : Fin n, stratum k j
    let Iint (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
      ∫ t in T k, F t ^ 2
    let Jregion (m : ℕ) (j j' : Fin n) : Set ((Fin m → ℝ) × ℝ × ℝ) :=
      {q | (∑ i, q.1 i) ≤ max (A j.succ - ε) (A j'.succ - ε) ∧
        (∑ i, q.1 i) + q.2.1 ∈ Set.Icc (A j.castSucc + ε) (A j.succ + ε) ∧
        (∑ i, q.1 i) + q.2.2 ∈ Set.Icc (A j'.castSucc + ε) (A j'.succ + ε)}
    let Jint (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
      ∑ j : Fin n, ∑ j' : Fin n,
        ∫ q in Jregion m j j', F (Fin.snoc q.1 q.2.1) * F (Fin.snoc q.1 q.2.2)
    let Kregion (m : ℕ) (j j' : Fin n) : Set (Fin (m + 1) → ℝ) :=
      {t | max (A j.succ - ε) (A j'.succ - ε) < ∑ i, Fin.init t i ∧
        (∑ i, t i) ∈ Set.Icc (A j.castSucc + ε) (A j.succ + ε)}
    let Kint (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
      ∑ j : Fin n, ∑ j' : Fin n, ∫ t in Kregion m j j', F t ^ 2
    ∃ F : (Fin (44 + 1) → ℝ) → ℝ,
      (∀ (σ : Equiv.Perm (Fin (44 + 1))) (t : Fin (44 + 1) → ℝ), F (t ∘ σ) = F t) ∧
      MeasureTheory.MemLp F 2 (MeasureTheory.volume.restrict (T (44 + 1))) ∧
      (∀ t, t ∉ T (44 + 1) → F t = 0) ∧
      0 < Iint (44 + 1) F ∧
      Iint (44 + 1) F < (44 + 1 : ℝ) * (1 - 0) * Jint 44 F - (44 + 1 : ℝ) * 0 * Kint 44 F) := by
  apply solve witnessP_cont witnessP_symm witnessP_pos
  apply energy_certificate hj
  rw [charge_checked h0 hs h1 h2]
  exact target_positive


end Bgp212
end
end
