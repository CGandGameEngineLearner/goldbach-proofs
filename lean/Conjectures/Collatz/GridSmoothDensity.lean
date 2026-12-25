import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

namespace EsythiumGridSmooth
private def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2
private def run (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => step y) k
private def reaches (x y : ℕ) : Prop := ∃ k, run k x = y
private def fresh (s : ℕ) : Prop := ∀ j : ℕ, 0 < j → run j s ≠ s
private def unitOdd (s : ℕ) : Prop := 0 < s ∧ s % 2 = 1 ∧ s % 3 ≠ 0

private theorem run_add (a b x : ℕ) : run (a+b) x = run b (run a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg step ih

private theorem run_first (j x : ℕ) : run (j+1) x = run j (step x) := by
  have h := run_add 1 j x
  rw [Nat.add_comm 1 j] at h
  exact h

private theorem step_double (v : ℕ) : step (2*v) = v := by
  unfold step
  split <;> omega

private theorem run_dyadic (k j s : ℕ) (h : j ≤ k) :
    run j (2^k*s) = 2^(k-j)*s := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have he : 2^(k+1)*s = 2*(2^k*s) := by ring
      rw [run_first, he, step_double, ih k (by omega), show k+1-(j+1)=k-j by omega]

private structure edge (s u e : ℕ) : Prop where
  pos : 0 < e
  odd : u % 2 = 1
  hit : run e u = s
  mid : ∀ j, 0 < j → j < e → run j u % 2 = 0

private theorem make_edge {s u e : ℕ} (he : 0 < e) (hu : u % 2=1)
    (eqn : 3*u+1 = 2^e*s) : edge s u e := by
  cases e with
  | zero => omega
  | succ k =>
    have eh : 3*u+1 = 2*(2^k*s) := eqn.trans (by ring)
    have hfirst : step u = 2^k*s := by
      unfold step
      rw [ite_eq_right (by have := hu; omega), eh]
      omega
    refine ⟨by omega, hu, ?_, ?_⟩
    · rw [run_first,hfirst,run_dyadic k k s (by omega)]
      simp
    · intro j hj hjk
      cases j with
      | zero => omega
      | succ j =>
        have hk : j ≤ k := by omega
        rw [run_first,hfirst,run_dyadic k j s hk]
        have hh : 2^(k-j)*s = 2*(2^(k-j-1)*s) := by
          have hpow : 2^(k-j) = 2^(k-j-1+1) := congrArg (fun z : ℕ => 2^z) (by omega)
          rw [hpow,pow_succ]
          ring
        rw [hh]
        omega

private theorem shift_fresh {s u e : ℕ} (hs : fresh s) (hit : run e u = s) : fresh u := by
  intro j hj hju
  apply hs j hj
  calc
    run j s = run (e+j) u := by rw [run_add,hit]
    _ = run (j+e) u := by rw [Nat.add_comm e j]
    _ = s := by rw [run_add,hju,hit]

private theorem time_unique {x s a b : ℕ} (hs : fresh s)
    (ha : run a x=s) (hb : run b x=s) : a=b := by
  have cmp : ∀ a b, a < b → run a x = s → run b x = s → False := by
    intro a b lt ha hb
    have eqn : a+(b-a)=b := by omega
    apply hs (b-a) (by omega)
    calc run (b-a) s = run (a+(b-a)) x := by rw [run_add,ha]
         _ = s := by rw [eqn,hb]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact cmp a b h ha hb
  · exact cmp b a h hb ha

private theorem reaches_next {x u s e : ℕ} (hu : reaches x u) (he : run e u=s) :
    reaches x s := by
  obtain ⟨a,ha⟩ := hu
  exact ⟨a+e, by rw [run_add,ha,he]⟩

private theorem choose_three (s : ℕ) (hs : unitOdd s) :
    ∃ e f g u v w : ℕ, e < f ∧ f < g ∧
       unitOdd u ∧ unitOdd v ∧ unitOdd w ∧
       edge s u e ∧ edge s v f ∧ edge s w g ∧
       u ≤ 6*s ∧ v ≤ 22*s ∧ w ≤ 342*s := by
  obtain ⟨hs1,hs2,hs3⟩ := hs
  have hdiv := Nat.mod_add_div s 18
  have hr : s % 18 = 1 ∨ s % 18 = 5 ∨ s % 18 = 7 ∨ s % 18 = 11 ∨
            s % 18 = 13 ∨ s % 18 = 17 := by omega
  rcases hr with h|h|h|h|h|h
  · let q := s / 18
    have hq : s = 18*q+1 := by dsimp [q]; omega
    let u := 24*q+1
    have hu : unitOdd u := by dsimp [unitOdd,u]; omega
    let v := 96*q+5
    have hv : unitOdd v := by dsimp [unitOdd,v]; omega
    let w := 1536*q+85
    have hw : unitOdd w := by dsimp [unitOdd,w]; omega
    refine ⟨2,4,8,u,v,w,by decide,by decide,hu,hv,hw,?_,?_,?_,?_,?_,?_⟩
    · apply make_edge (by decide) hu.2.1
      norm_num [u] ; omega
    · apply make_edge (by decide) hv.2.1
      norm_num [v] ; omega
    · apply make_edge (by decide) hw.2.1
      norm_num [w] ; omega
    all_goals dsimp [u,v,w] ; omega
  · let q := s / 18
    have hq : s = 18*q+5 := by dsimp [q]; omega
    let u := 48*q+13
    have hu : unitOdd u := by dsimp [unitOdd,u]; omega
    let v := 192*q+53
    have hv : unitOdd v := by dsimp [unitOdd,v]; omega
    let w := 3072*q+853
    have hw : unitOdd w := by dsimp [unitOdd,w]; omega
    refine ⟨3,5,9,u,v,w,by decide,by decide,hu,hv,hw,?_,?_,?_,?_,?_,?_⟩
    · apply make_edge (by decide) hu.2.1
      norm_num [u] ; omega
    · apply make_edge (by decide) hv.2.1
      norm_num [v] ; omega
    · apply make_edge (by decide) hw.2.1
      norm_num [w] ; omega
    all_goals dsimp [u,v,w] ; omega
  · let q := s / 18
    have hq : s = 18*q+7 := by dsimp [q]; omega
    let u := 96*q+37
    have hu : unitOdd u := by dsimp [unitOdd,u]; omega
    let v := 384*q+149
    have hv : unitOdd v := by dsimp [unitOdd,v]; omega
    let w := 6144*q+2389
    have hw : unitOdd w := by dsimp [unitOdd,w]; omega
    refine ⟨4,6,10,u,v,w,by decide,by decide,hu,hv,hw,?_,?_,?_,?_,?_,?_⟩
    · apply make_edge (by decide) hu.2.1
      norm_num [u] ; omega
    · apply make_edge (by decide) hv.2.1
      norm_num [v] ; omega
    · apply make_edge (by decide) hw.2.1
      norm_num [w] ; omega
    all_goals dsimp [u,v,w] ; omega
  · let q := s / 18
    have hq : s = 18*q+11 := by dsimp [q]; omega
    let u := 12*q+7
    have hu : unitOdd u := by dsimp [unitOdd,u]; omega
    let v := 48*q+29
    have hv : unitOdd v := by dsimp [unitOdd,v]; omega
    let w := 768*q+469
    have hw : unitOdd w := by dsimp [unitOdd,w]; omega
    refine ⟨1,3,7,u,v,w,by decide,by decide,hu,hv,hw,?_,?_,?_,?_,?_,?_⟩
    · apply make_edge (by decide) hu.2.1
      norm_num [u] ; omega
    · apply make_edge (by decide) hv.2.1
      norm_num [v] ; omega
    · apply make_edge (by decide) hw.2.1
      norm_num [w] ; omega
    all_goals dsimp [u,v,w] ; omega
  · let q := s / 18
    have hq : s = 18*q+13 := by dsimp [q]; omega
    let u := 24*q+17
    have hu : unitOdd u := by dsimp [unitOdd,u]; omega
    let v := 384*q+277
    have hv : unitOdd v := by dsimp [unitOdd,v]; omega
    let w := 1536*q+1109
    have hw : unitOdd w := by dsimp [unitOdd,w]; omega
    refine ⟨2,6,8,u,v,w,by decide,by decide,hu,hv,hw,?_,?_,?_,?_,?_,?_⟩
    · apply make_edge (by decide) hu.2.1
      norm_num [u] ; omega
    · apply make_edge (by decide) hv.2.1
      norm_num [v] ; omega
    · apply make_edge (by decide) hw.2.1
      norm_num [w] ; omega
    all_goals dsimp [u,v,w] ; omega
  · let q := s / 18
    have hq : s = 18*q+17 := by dsimp [q]; omega
    let u := 12*q+11
    have hu : unitOdd u := by dsimp [unitOdd,u]; omega
    let v := 192*q+181
    have hv : unitOdd v := by dsimp [unitOdd,v]; omega
    let w := 768*q+725
    have hw : unitOdd w := by dsimp [unitOdd,w]; omega
    refine ⟨1,5,7,u,v,w,by decide,by decide,hu,hv,hw,?_,?_,?_,?_,?_,?_⟩
    · apply make_edge (by decide) hu.2.1
      norm_num [u] ; omega
    · apply make_edge (by decide) hv.2.1
      norm_num [v] ; omega
    · apply make_edge (by decide) hw.2.1
      norm_num [w] ; omega
    all_goals dsimp [u,v,w] ; omega

private theorem ret_mult {x n : ℕ} (h : run n x=x) (k : ℕ) :
    run (k*n) x=x := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [Nat.succ_mul,run_add,ih,h]

private theorem ret_shift {x n : ℕ} (h : run n x = x) (j : ℕ) :
    run n (run j x) = run j x := by
  calc run n (run j x) = run (j+n) x := (run_add _ _ _).symm
       _ = run (n+j) x := by rw [Nat.add_comm j n]
       _ = run j x := by rw [run_add,h]

private theorem pinj {x y a b e : ℕ} (ha : 0<a) (hb : 0<b)
    (hxa : run a x=x) (hyb : run b y=y) (he : run e x=run e y) : x=y := by
  let M := (e+1)*(a*b)
  have hMe : e ≤ M := by
    have hab := Nat.mul_pos ha hb
    calc e ≤ e+1 := by omega
         _ = (e+1)*1 := by simp
         _ ≤ M := Nat.mul_le_mul_left _ hab
  have hMa : run M x=x := by
    have heq : M = ((e+1)*b)*a := by dsimp [M]; ac_rfl
    rw [heq]; exact ret_mult hxa _
  have hMb : run M y=y := by
    have heq : M = ((e+1)*a)*b := by dsimp [M]; ac_rfl
    rw [heq]; exact ret_mult hyb _
  have hsum : e+(M-e)=M := by omega
  calc x = run M x := hMa.symm
       _ = run (M-e) (run e x) := by rw [←run_add,hsum]
       _ = run (M-e) (run e y) := by rw [he]
       _ = run M y := by rw [←run_add,hsum]
       _ = y := hMb

private theorem at_least_one_fresh {s u v e f : ℕ} (hu : edge s u e)
    (hv : edge s v f) (hef : e<f) : fresh u ∨ fresh v := by
  classical
  by_contra hn
  have hnu : ¬fresh u := fun h => hn (Or.inl h)
  have hnv : ¬fresh v := fun h => hn (Or.inr h)
  unfold fresh at hnu hnv
  push Not at hnu hnv
  obtain ⟨a,ha,ha'⟩ := hnu
  obtain ⟨b,hb,hb'⟩ := hnv
  have et : run e u = run e (run (f-e) v) := by
    rw [←run_add,show f-e+e=f by omega,hv.hit,hu.hit]
  have eq' := pinj ha hb ha' (ret_shift hb' (f-e)) et
  have hpar := hv.mid (f-e) (by omega) (by have := hu.pos; omega)
  rw [←eq'] at hpar
  have := hu.odd
  omega

private theorem fresh_root {t : ℕ} (ht : unitOdd t) :
    ∃ s, unitOdd s ∧ fresh s ∧ reaches s t ∧ s≤22*t := by
  obtain ⟨e,f,g,u,v,w,hef,hfg,hu,hv,hw,he,hf,hg,bu,bv,bw⟩ := choose_three t ht
  rcases at_least_one_fresh he hf hef with h|h
  · exact ⟨u,hu,h,⟨e,he.hit⟩,by omega⟩
  · exact ⟨v,hv,h,⟨f,hf.hit⟩,bv⟩

private noncomputable def src (s X : ℕ) : Finset ℕ := by
  classical
  let p : ℕ → Prop := fun i => (i+1) % 2=1 ∧ reaches (i+1) s
  exact @Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range X)

private theorem mem_src {i s X : ℕ} :
    i ∈ src s X ↔ i<X ∧ (i+1) % 2=1 ∧ reaches (i+1) s := by
  classical
  simp [src]

private theorem src_mono {x y X : ℕ} (h : reaches x y) : src x X ⊆ src y X := by
  intro i hi
  obtain ⟨hi,ho,hr⟩ := mem_src.mp hi
  obtain ⟨e,he⟩ := h
  exact mem_src.mpr ⟨hi,ho,reaches_next hr he⟩

private def F (w : List ℕ) : ℕ × ℕ :=
  w.foldr (fun e (z : ℕ × ℕ) => (3*z.1, z.1+2^e*z.2)) (1,0)
private def B (w : List ℕ) : ℕ := (F w).2
private theorem F_fst (v : List ℕ) : (F v).1 = 3^v.length := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    change 3*(F v).1 = 3^(v.length+1)
    rw [ih,pow_succ,Nat.mul_comm]
private theorem B_cons (e : ℕ) (v : List ℕ) : B (e::v) = 3^v.length + 2^e*B v := by
  change (F v).1 + 2^e*(F v).2 = 3^v.length + 2^e*B v
  rw [F_fst]
  rfl

private def valid (y : ℕ) (w : List ℕ) : Prop :=
  (∀ e ∈ w, 0<e) ∧ (2^w.sum*y) % (3^w.length) = B w % (3^w.length)

private inductive Path : ℕ → List ℕ → ℕ → Prop where
  | nil (x : ℕ) : Path x [] x
  | cons {x z y e v} (ed : edge z x e) (zodd : z % 2=1) (tail : Path z v y) : Path x (e::v) y

private theorem path_hit {x w y} (p : Path x w y) : run w.sum x = y := by
  induction p with
  | nil x => rfl
  | cons ed zodd tail ih => simpa [List.sum_cons,run_add,ed.hit] using ih

private theorem path_unique {x y u w} (p : Path x u y) (q : Path x w y)
    (hs : u.sum = w.sum) : u=w := by
  induction p generalizing w with
  | nil x =>
    cases q with
    | nil => rfl
    | cons ed zo tail => simp only [List.sum_nil,List.sum_cons] at hs; have := ed.pos; omega
  | @cons x z y e v ed zo tail ih =>
    cases q with
    | nil => simp only [List.sum_nil,List.sum_cons] at hs; have := ed.pos; omega
    | @cons _ z' _ e' v' ed' zo' tail' =>
      have hsame : e=e' := by
        apply le_antisymm
        · by_contra h
          have hpar := ed.mid e' ed'.pos (by omega)
          rw [ed'.hit] at hpar
          omega
        · by_contra h
          have hpar := ed'.mid e ed.pos (by omega)
          rw [ed.hit] at hpar
          omega
      subst e'
      have hz : z=z' := ed.hit.symm.trans ed'.hit
      subst z'
      simp only [List.sum_cons] at hs
      rw [ih tail' (by omega)]

private theorem decode {y : ℕ} (hy : 0<y) (ho : y % 2=1) (w : List ℕ) (hv : valid y w) :
    ∃ x : ℕ, 0<x ∧ x % 2=1 ∧ 3^w.length*x+B w=2^w.sum*y ∧ Path x w y := by
  induction w with
  | nil => exact ⟨y,hy,ho,by simp [B,F],Path.nil y⟩
  | cons e v ih =>
    let P := 3^v.length
    let E := 2^e
    let Z := 2^v.sum*y
    have hp : 0<P := by dsimp [P]; positivity
    have he : 0<e := hv.1 e (by simp)
    have hfull : E*Z ≡ P+E*B v [MOD P*3] := by
      have hc := hv.2
      simpa [Nat.ModEq,E,Z,P,List.length_cons,List.sum_cons,B_cons,pow_add,pow_succ,
        Nat.mul_assoc] using hc
    have hred : E*Z ≡ P+E*B v [MOD P] := hfull.of_mul_right 3
    have hpz : P ≡ 0 [MOD P] := by simp [Nat.ModEq]
    have hred' : E*Z ≡ E*B v [MOD P] := by
      simpa using hred.trans (hpz.add (Nat.ModEq.refl (E*B v)))
    have hco : Nat.Coprime P E := by
      exact ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    have htail : valid y v :=
      ⟨fun j hj => hv.1 j (by simp [hj]),Nat.ModEq.cancel_left_of_coprime hco hred'⟩
    obtain ⟨z,hz,hzo,hez,pt⟩ := ih htail
    change P*z+B v=Z at hez
    have hfac : P*(E*z)+E*B v ≡ P*1+E*B v [MOD P*3] := by
      calc P*(E*z)+E*B v = E*Z := by rw [←hez]; ring
           _ ≡ P+E*B v [MOD P*3] := hfull
           _ = P*1+E*B v := by simp
    have hmod : E*z ≡ 1 [MOD 3] :=
      Nat.ModEq.mul_left_cancel' (by omega : P≠0) (Nat.ModEq.add_right_cancel' _ hfac)
    have hpar : (E*z) % 2=0 := by
      have heq : e=e-1+1 := by omega
      dsimp [E]
      rw [heq,pow_succ]
      simp [Nat.mul_mod]
    let x := (E*z)/3
    have heq : 3*x+1=E*z := by
      have hd := Nat.mod_add_div (E*z) 3
      change E*z % 3=1 % 3 at hmod
      dsimp [x]; omega
    have hxo : x % 2=1 := by omega
    have hxp : 0<x := by omega
    have ed : edge z x e := make_edge he hxo heq
    refine ⟨x,hxp,hxo,?_,Path.cons ed hzo pt⟩
    simp only [List.length_cons,List.sum_cons,B_cons,pow_succ,pow_add]
    change P*3*x+(P+E*B v)=E*2^v.sum*y
    calc P*3*x+(P+E*B v) = P*(3*x+1)+E*B v := by ring
         _ = E*(P*z+B v) := by rw [heq]; ring
         _ = E*2^v.sum*y := by rw [hez]; dsimp [Z]; ring

private noncomputable def reciprocalSq (i : ℕ) : ℝ := 1/(i:ℝ)^2

private theorem tail_range (L : ℕ) (hL : 0<L) (K : ℕ) :
    (∑ i ∈ Finset.range (K+1), if L<i then reciprocalSq i else 0) ≤
      1/(L:ℝ) - 1/((max L K : ℕ):ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hi : L<k+1
    · rw [ite_eq_left hi, max_eq_right (by omega : L≤k+1)]
      rw [max_eq_right (by omega : L≤k)] at ih
      have hk : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
      have hkk : 0<(k:ℝ)+1 := by positivity
      have hstep : reciprocalSq (k+1) ≤ 1/(k:ℝ) - 1/((k:ℝ)+1) := by
        unfold reciprocalSq
        push_cast
        field_simp
        nlinarith
      push_cast
      linarith
    · rw [ite_eq_right hi, max_eq_left (by omega : k+1≤L)]
      rw [max_eq_left (by omega : k≤L)] at ih
      linarith

private theorem tail_finset (L : ℕ) (hL : 0<L) (I : Finset ℕ) (hi : ∀ i∈I,L<i) :
    (∑ i ∈ I,reciprocalSq i) ≤ 1/(L:ℝ) := by
  classical
  let K := I.sup id
  have sub : I ⊆ Finset.range (K+1) := by
    intro i him
    have hle : i≤K := Finset.le_sup (f:=id) him
    exact Finset.mem_range.mpr (by omega)
  let g : ℕ → ℝ := fun i => if L<i then reciprocalSq i else 0
  have hsame : (∑ i ∈ I,reciprocalSq i)=∑ i ∈ I,g i := by
    apply Finset.sum_congr rfl
    intro i him
    simp [g,hi i him]
  have hnon : ∀ i, 0 ≤ g i := by intro i; dsimp [g]; split <;> simp [reciprocalSq]
  calc (∑ i ∈ I,reciprocalSq i) = ∑ i ∈ I,g i := hsame
       _ ≤ ∑ i ∈ Finset.range (K+1),g i := Finset.sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; exact hnon i)
       _ ≤ 1/(L:ℝ)-1/((max L K:ℕ):ℝ) := tail_range L hL K
       _ ≤ 1/(L:ℝ) := sub_le_self _ (by positivity)

private noncomputable def mass (Y : ℕ) (w : List ℕ) : ℝ :=
  (((Y:ℝ)*3^w.length)/(Y*(3:ℝ)^w.length+(2:ℝ)^w.sum))^2

private theorem mass_le_one (Y : ℕ) (w : List ℕ) : mass Y w ≤ 1 := by
  unfold mass
  have hd : 0<(Y:ℝ)*(3:ℝ)^w.length+(2:ℝ)^w.sum := by positivity
  have h : (Y:ℝ)*(3:ℝ)^w.length/(Y*(3:ℝ)^w.length+(2:ℝ)^w.sum) ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    have : 0 ≤ (2:ℝ)^w.sum := by positivity
    linarith
  simpa using pow_le_pow_left₀ (by positivity) h 2

private theorem mass_le_tail {Y s x : ℕ} (w : List ℕ) (hx : 0<x)
    (hxs : 3^w.length*x ≤ 2^w.sum*s) :
    mass Y w ≤ ((s:ℝ)*Y)^2*reciprocalSq x := by
  have heq : (3:ℝ)^w.length*x ≤ (2:ℝ)^w.sum*s := by exact_mod_cast hxs
  have hd : 0<(Y:ℝ)*(3:ℝ)^w.length+(2:ℝ)^w.sum := by positivity
  have hxr : 0<(x:ℝ) := by exact_mod_cast hx
  have hp : (Y:ℝ)*(3:ℝ)^w.length/(Y*(3:ℝ)^w.length+(2:ℝ)^w.sum) ≤ (s:ℝ)*Y/x := by
    apply (div_le_div_iff₀ hd hxr).mpr
    have hm := mul_le_mul_of_nonneg_left heq (Nat.cast_nonneg Y)
    have hn : 0≤ (s:ℝ)*Y*(Y*(3:ℝ)^w.length) := by positivity
    nlinarith only [hm,hn]
  have he := pow_le_pow_left₀ (by positivity) hp 2
  calc mass Y w ≤ ((s:ℝ)*Y/x)^2 := he
       _ = _ := by rw [div_pow]; simp [reciprocalSq,div_eq_mul_inv]

private theorem mass_split (s Y L : ℕ) (hu : unitOdd s) (hs : fresh s) (hL : 0<L)
    (W : Finset (List ℕ)) (hw : ∀ w∈W, valid s w) :
    (∑ w ∈ W, mass Y w) ≤ ((src s L).card:ℝ) + ((s:ℝ)*Y)^2/(L:ℝ) := by
  classical
  let f : List ℕ → ℕ := fun w => if h : valid s w then (decode hu.1 hu.2.1 w h).choose else 0
  have hf (w) (h : valid s w) : 0<f w ∧ f w % 2=1 ∧ 3^w.length*f w+B w=2^w.sum*s ∧ Path (f w) w s := by
    simpa [f,h] using (decode hu.1 hu.2.1 w h).choose_spec
  have finj : Set.InjOn f (W:Set (List ℕ)) := by
    intro a ha b hb h
    obtain ⟨_,_,_,pa⟩ := hf a (hw a ha)
    obtain ⟨_,_,_,pb⟩ := hf b (hw b hb)
    rw [h] at pa
    exact path_unique pa pb (time_unique hs (path_hit pa) (path_hit pb))
  let A := W.filter fun w => f w≤L
  let C := W.filter fun w => ¬f w≤L
  have hA : A⊆W := Finset.filter_subset _ _
  have hC : C⊆W := Finset.filter_subset _ _
  have hcard : A.card ≤ (src s L).card := by
    refine Finset.card_le_card_of_injOn (fun w => f w-1) ?_ ?_
    · intro w h
      obtain ⟨hp,ho,_,p⟩ := hf w (hw w (hA h))
      have hbound := (Finset.mem_filter.mp h).2
      change f w≤L at hbound
      exact mem_src.mpr ⟨by change f w-1<L; omega,by rwa [show f w-1+1=f w by omega],by
        rw [show f w-1+1=f w by omega]
        exact ⟨_,path_hit p⟩⟩
    · intro u h u' h' he
      have hp := (hf u (hw u (hA h))).1
      have hp' := (hf u' (hw u' (hA h'))).1
      apply finj (hA h) (hA h')
      change f u-1=f u'-1 at he
      omega
  have hshort : (∑ w ∈ A, mass Y w) ≤ ((src s L).card:ℝ) := by
    have h1 := Finset.sum_le_card_nsmul A (mass Y) 1 (fun w _ => mass_le_one Y w)
    simp only [nsmul_eq_mul,mul_one] at h1
    exact h1.trans (by exact_mod_cast hcard)
  have hlong : (∑ w ∈ C, mass Y w) ≤ ((s:ℝ)*Y)^2/(L:ℝ) := by
    have hs' := tail_finset L hL (C.image f) (by
      intro i hi
      obtain ⟨w,hw',rfl⟩ := Finset.mem_image.mp hi
      have := (Finset.mem_filter.mp hw').2
      omega)
    rw [Finset.sum_image (finj.mono hC)] at hs'
    calc (∑ w ∈ C, mass Y w) ≤ ∑ w ∈ C, ((s:ℝ)*Y)^2*reciprocalSq (f w) := by
           apply Finset.sum_le_sum
           intro w h
           obtain ⟨hp,_,heq,_⟩ := hf w (hw w (hC h))
           exact mass_le_tail w hp (by omega)
         _ = ((s:ℝ)*Y)^2*∑ w ∈ C,reciprocalSq (f w) := (Finset.mul_sum ..).symm
         _ ≤ ((s:ℝ)*Y)^2*(1/(L:ℝ)) := mul_le_mul_of_nonneg_left hs' (by positivity)
         _ = ((s:ℝ)*Y)^2/(L:ℝ) := by ring
  have hsplit : (∑ w ∈ A,mass Y w)+(∑ w ∈ C,mass Y w)=∑ w ∈ W,mass Y w :=
    Finset.sum_filter_add_sum_filter_not W (fun w => f w≤L) _
  linarith

private theorem ceil_transfer {s t : ℕ} (hreach : reaches s t)
    (hu : unitOdd s) (hs : fresh s) {c : ℝ} (hc : 0<c) {A : ℕ}
    (hW : ∀ Y : ℕ, A≤Y → ∃ W : Finset (List ℕ), (∀ w∈W,valid s w) ∧ c*Y ≤ ∑ w ∈ W,mass Y w) :
    ∃ b : ℝ, 0<b ∧ ∃ Z : ℕ, ∀ X : ℕ, Z≤X → b*X≤((src t X).card:ℝ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*(s:ℝ)^2/c)
  have hJr : 0<(J:ℝ) := lt_of_le_of_lt (by positivity) hJ
  have hJn : 0<J := by exact_mod_cast hJr
  have hsc : 2*(s:ℝ)^2 ≤ (J:ℝ)*c := (div_lt_iff₀ hc).mp hJ |>.le
  refine ⟨c/(4*(J:ℝ)),by positivity,(A+1)*J,?_⟩
  intro X hX
  let Y := X/J
  have hYa : A+1 ≤ Y := (Nat.le_div_iff_mul_le hJn).mpr hX
  have hY : 0<Y := by omega
  have hYr : 0<(Y:ℝ) := by exact_mod_cast hY
  have hL : 0<J*Y := Nat.mul_pos hJn hY
  have hLX : J*Y ≤ X := Nat.mul_div_le X J
  have hXupper : X ≤ 2*(J*Y) := by
    have hd := Nat.mod_add_div X J
    have hm := Nat.mod_lt X hJn
    have hJY : J ≤ J*Y := by simpa using Nat.mul_le_mul_left J (show 1≤Y by omega)
    change X % J+J*Y=X at hd
    omega
  obtain ⟨W,hw,hwc⟩ := hW Y (by omega)
  have hsum := mass_split s Y (J*Y) hu hs hL W hw
  have htail : ((s:ℝ)*Y)^2/((J*Y:ℕ):ℝ) ≤ c*Y/2 := by
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    have hprod := mul_le_mul_of_nonneg_right hsc (sq_nonneg (Y:ℝ))
    nlinarith only [hprod]
  have hn : c*Y/2 ≤ ((src s (J*Y)).card:ℝ) := by linarith
  have hsub : src s (J*Y) ⊆ src t X := by
    intro i hi
    obtain ⟨hit,ho,hr⟩ := mem_src.mp hi
    obtain ⟨e,he⟩ := hreach
    exact mem_src.mpr ⟨by omega,ho,reaches_next hr he⟩
  have hbound : ((src s (J*Y)).card:ℝ) ≤ ((src t X).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hXr : (X:ℝ) ≤ 2*((J:ℝ)*Y) := by exact_mod_cast hXupper
  calc c/(4*(J:ℝ))*X = (c*X)/(4*(J:ℝ)) := by ring
       _ ≤ c*Y/2 := by
         apply (div_le_iff₀ (by positivity)).mpr
         have h := mul_le_mul_of_nonneg_left hXr hc.le
         nlinarith only [h]
       _ ≤ _ := hn.trans hbound

theorem gridSmoothDensityFrozen :
    by
      classical
      exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let UnitOdd : ℕ → Prop := fun s => 0 < s ∧ s % 2 = 1 ∧ s % 3 ≠ 0; let Fresh : ℕ → Prop := fun s => ∀ j : ℕ, 0 < j → Tn j s ≠ s; let N : ℕ → ℕ → ℕ := fun t X => cnt X (fun i => (i + 1) % 2 = 1 ∧ R (i + 1) t); let B : List ℕ → ℕ := fun w => (w.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).2; let Valid : ℕ → List ℕ → Prop := fun y w => (∀ e ∈ w, 0 < e) ∧ (2 ^ w.sum * y) % (3 ^ w.length) = B w % (3 ^ w.length); let mass : ℕ → List ℕ → ℝ := fun Y w => (((Y : ℝ) * 3 ^ w.length) / (Y * (3 : ℝ) ^ w.length + (2 : ℝ) ^ w.sum)) ^ 2; (∀ s : ℕ, UnitOdd s → Fresh s → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ Y : ℕ, A ≤ Y → ∃ W : Finset (List ℕ), (∀ w ∈ W, Valid s w) ∧ c * Y ≤ ∑ w ∈ W, mass Y w) → ∀ t : ℕ, UnitOdd t → ∃ b : ℝ, 0 < b ∧ ∃ Z : ℕ, ∀ X : ℕ, Z ≤ X → b * X ≤ (N t X : ℝ)) := by
  classical
  change (∀ s : ℕ, unitOdd s → fresh s → ∃ c : ℝ, 0<c ∧ ∃ A : ℕ, ∀ Y : ℕ, A≤Y →
    ∃ W : Finset (List ℕ), (∀ w∈W, valid s w) ∧ c*Y≤∑ w ∈ W,mass Y w) →
      ∀ t : ℕ, unitOdd t → ∃ b : ℝ, 0<b ∧ ∃ Z : ℕ, ∀ X : ℕ, Z≤X → b*X≤((src t X).card:ℝ)
  intro hypothesis t ht
  obtain ⟨s,hu,hs,hreach,_⟩ := fresh_root ht
  obtain ⟨c,hc,A,hY⟩ := hypothesis s hu hs
  exact ceil_transfer hreach hu hs hc hY

end EsythiumGridSmooth

theorem Conjectures.Collatz.GridSmoothDensity : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let UnitOdd : ℕ → Prop := fun s => 0 < s ∧ s % 2 = 1 ∧ s % 3 ≠ 0; let Fresh : ℕ → Prop := fun s => ∀ j : ℕ, 0 < j → Tn j s ≠ s; let N : ℕ → ℕ → ℕ := fun t X => cnt X (fun i => (i + 1) % 2 = 1 ∧ R (i + 1) t); let B : List ℕ → ℕ := fun w => (w.foldr (fun e (z : ℕ × ℕ) => (3 * z.1, z.1 + 2 ^ e * z.2)) (1, 0)).2; let Valid : ℕ → List ℕ → Prop := fun y w => (∀ e ∈ w, 0 < e) ∧ (2 ^ w.sum * y) % (3 ^ w.length) = B w % (3 ^ w.length); let mass : ℕ → List ℕ → ℝ := fun Y w => (((Y : ℝ) * 3 ^ w.length) / (Y * (3 : ℝ) ^ w.length + (2 : ℝ) ^ w.sum)) ^ 2; (∀ s : ℕ, UnitOdd s → Fresh s → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ Y : ℕ, A ≤ Y → ∃ W : Finset (List ℕ), (∀ w ∈ W, Valid s w) ∧ c * Y ≤ ∑ w ∈ W, mass Y w) → ∀ t : ℕ, UnitOdd t → ∃ b : ℝ, 0 < b ∧ ∃ Z : ℕ, ∀ X : ℕ, Z ≤ X → b * X ≤ (N t X : ℝ))) := by
  exact EsythiumGridSmooth.gridSmoothDensityFrozen
