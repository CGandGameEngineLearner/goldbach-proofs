import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/- Private stand-alone candidate. No use of other submitted modules.
   Helpers model the frozen shortcut Collatz dynamics literally. -/
namespace EsythiumGridCubic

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

private theorem make_edge {s u e : ℕ} (he : 0 < e) (hu : unitOdd u)
    (eqn : 3*u+1 = 2^e*s) : edge s u e := by
  cases e with
  | zero => omega
  | succ k =>
    have eh : 3*u+1 = 2*(2^k*s) := eqn.trans (by ring)
    have hfirst : step u = 2^k*s := by
      unfold step
      rw [ite_eq_right (by have := hu.2.1; omega), eh]
      omega
    refine ⟨by omega, hu.2.1, ?_, ?_⟩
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

private theorem no_mixed {x s u v e f : ℕ} (hs : fresh s)
    (hu : edge s u e) (hv : edge s v f) (hef : e<f)
    (hxu : reaches x u) (hxv : reaches x v) : False := by
  obtain ⟨a,ha⟩ := hxu
  obtain ⟨b,hb⟩ := hxv
  have hA : run (a+e) x=s := by rw [run_add,ha,hu.hit]
  have hB : run (b+f) x=s := by rw [run_add,hb,hv.hit]
  have hab := time_unique hs hA hB
  have eqn : b+(a-b)=a := by omega
  have hmid : run (a-b) v = u := by
    calc run (a-b) v = run (b+(a-b)) x := by rw [run_add,hb]
         _ = u := by rw [eqn,ha]
  have hme := hv.mid (a-b) (by omega) (by have := hu.pos; omega)
  rw [hmid] at hme
  have := hu.odd
  omega

private theorem reaches_next {x u s e : ℕ} (hu : reaches x u) (he : run e u=s) :
    reaches x s := by
  obtain ⟨a,ha⟩ := hu
  exact ⟨a+e, by rw [run_add,ha,he]⟩

private theorem fresh_no_back {s u e : ℕ} (hs : fresh s) (hu : edge s u e) :
    ¬reaches s u := by
  rintro ⟨a,ha⟩
  exact hs (a+e) (by have := hu.pos; omega) (by rw [run_add,ha,hu.hit])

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
    · apply make_edge (by decide) hu
      norm_num [u] ; omega
    · apply make_edge (by decide) hv
      norm_num [v] ; omega
    · apply make_edge (by decide) hw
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
    · apply make_edge (by decide) hu
      norm_num [u] ; omega
    · apply make_edge (by decide) hv
      norm_num [v] ; omega
    · apply make_edge (by decide) hw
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
    · apply make_edge (by decide) hu
      norm_num [u] ; omega
    · apply make_edge (by decide) hv
      norm_num [v] ; omega
    · apply make_edge (by decide) hw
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
    · apply make_edge (by decide) hu
      norm_num [u] ; omega
    · apply make_edge (by decide) hv
      norm_num [v] ; omega
    · apply make_edge (by decide) hw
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
    · apply make_edge (by decide) hu
      norm_num [u] ; omega
    · apply make_edge (by decide) hv
      norm_num [v] ; omega
    · apply make_edge (by decide) hw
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
    · apply make_edge (by decide) hu
      norm_num [u] ; omega
    · apply make_edge (by decide) hv
      norm_num [v] ; omega
    · apply make_edge (by decide) hw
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

private theorem self_src {s X : ℕ} (hs : unitOdd s) (hx : s≤X) : s-1 ∈ src s X := by
  have : 0<s := hs.1
  rw [mem_src,show s-1+1=s by omega]
  exact ⟨by omega, hs.2.1, ⟨0,rfl⟩⟩

private theorem pair_disj {s u v e f X : ℕ} (hs : fresh s) (hu : edge s u e)
    (hv : edge s v f) (hef : e < f) : Disjoint (src u X) (src v X) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact no_mixed hs hu hv hef (mem_src.mp hi).2.2 (mem_src.mp hj).2.2

private theorem no_self_src {s u e X : ℕ} (hs : fresh s) (hu : edge s u e)
    (hspos : 0<s) : s-1 ∉ src u X := by
  intro h
  have hr := (mem_src.mp h).2.2
  rw [show s-1+1=s by omega] at hr
  exact fresh_no_back hs hu hr

private theorem sum_children {s u v w e f g X : ℕ} (hs : fresh s) (hunit : unitOdd s)
    (hX : s≤X) (hu : edge s u e) (hv : edge s v f) (hw : edge s w g)
    (hef : e<f) (hfg : f<g) :
    (src u X).card+(src v X).card+(src w X).card < (src s X).card := by
  classical
  have huv : Disjoint (src u X) (src v X) := pair_disj hs hu hv hef
  have huw : Disjoint (src u X) (src w X) := pair_disj hs hu hw (lt_trans hef hfg)
  have hvw : Disjoint (src v X) (src w X) := pair_disj hs hv hw hfg
  have hd : Disjoint (src u X ∪ src v X) (src w X) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases Finset.mem_union.mp hi with h|h
    · exact Finset.disjoint_left.mp huw h hj
    · exact Finset.disjoint_left.mp hvw h hj
  have hb : (src u X ∪ src v X) ∪ src w X ⊆ src s X := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · rcases Finset.mem_union.mp h with h'|h'
      · exact src_mono ⟨e,hu.hit⟩ h'
      · exact src_mono ⟨f,hv.hit⟩ h'
    · exact src_mono ⟨g,hw.hit⟩ h
  have hmiss : s-1 ∉ (src u X ∪ src v X) ∪ src w X := by
    simp only [Finset.mem_union,not_or]
    exact ⟨⟨no_self_src hs hu hunit.1,no_self_src hs hv hunit.1⟩,
            no_self_src hs hw hunit.1⟩
  have hlt : ((src u X ∪ src v X) ∪ src w X) ⊂ src s X := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hb,?_⟩
    intro eqn
    exact hmiss (eqn ▸ self_src hunit hX)
  have := Finset.card_lt_card hlt
  rwa [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint huv] at this

private theorem triple_induction (X : ℕ) :
    ∀ n s, (src s X).card=n → unitOdd s → fresh s → s≤X →
    X ≤342*s*n^3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hN hunit hs hX
    have hpos : 0<n := by rw [←hN]; exact Finset.card_pos.mpr ⟨_,self_src hunit hX⟩
    by_cases hbase : X < 342*s
    · have hc : 1≤n^3 := Nat.one_le_pow 3 n hpos
      calc X ≤ 342*s := by omega
           _ = (342*s)*1 := by simp
           _ ≤ (342*s)*n^3 := Nat.mul_le_mul_left _ hc
    have hl : 342*s ≤ X := by omega
    obtain ⟨e,f,g,u,v,w,hef,hfg,hu,hv,hw,eu,ev,ew,bu,bv,bw⟩ := choose_three s hunit
    have hsum := sum_children hs hunit hX eu ev ew hef hfg
    rw [hN] at hsum
    let a := (src u X).card
    let b := (src v X).card
    let c := (src w X).card
    change a+b+c<n at hsum
    have hA : X≤342*u*a^3 := ih a (by omega) u rfl hu (shift_fresh hs eu.hit) (by omega)
    have hB : X≤342*v*b^3 := ih b (by omega) v rfl hv (shift_fresh hs ev.hit) (by omega)
    have hC : X≤342*w*c^3 := ih c (by omega) w rfl hw (shift_fresh hs ew.hit) (by omega)
    have hsplit : 15*a ≤ 8*n ∨ 15*b ≤ 5*n ∨ 15*c ≤ 2*n := by omega
    have weigh {x y r : ℕ} (hy : X≤342*x*y^3) (hx : x≤r*s) (hc : r*y^3≤n^3) :
        X≤342*s*n^3 := by
      calc X ≤ 342*x*y^3 := hy
           _ ≤ 342*(r*s)*y^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
           _ = 342*s*(r*y^3) := by ring
           _ ≤ 342*s*n^3 := Nat.mul_le_mul_left _ hc
    rcases hsplit with h|h|h
    · apply weigh hA bu
      have hc := Nat.pow_le_pow_left h 3
      rw [mul_pow,mul_pow] at hc
      norm_num at hc
      omega
    · apply weigh hB bv
      have hc := Nat.pow_le_pow_left h 3
      rw [mul_pow,mul_pow] at hc
      norm_num at hc
      omega
    · apply weigh hC bw
      have hc := Nat.pow_le_pow_left h 3
      rw [mul_pow,mul_pow] at hc
      norm_num at hc
      omega

theorem gridCubicCountFrozen :
    by
      classical
      exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let UnitOdd : ℕ → Prop := fun s => 0 < s ∧ s % 2 = 1 ∧ s % 3 ≠ 0; let N : ℕ → ℕ → ℕ := fun t X => cnt X (fun i => (i + 1) % 2 = 1 ∧ R (i + 1) t); ∀ t X : ℕ, UnitOdd t → t ≤ X → X ≤ 7524 * t * (N t X) ^ 3) := by
  classical
  change ∀ t X, unitOdd t → t ≤ X → X ≤ 7524*t*(src t X).card^3
  intro t X ht hX
  obtain ⟨s,hu,hs,hrt,hst⟩ := fresh_root ht
  by_cases hx : s≤X
  · have h0 := triple_induction X _ s rfl hu hs hx
    have h1 := Finset.card_le_card (src_mono (X:=X) hrt)
    calc X ≤ 342*s*(src s X).card^3 := h0
         _ ≤ 342*(22*t)*(src s X).card^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hst)
         _ = 7524*t*(src s X).card^3 := by ring
         _ ≤ 7524*t*(src t X).card^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
  · have hp : 0 < (src t X).card := Finset.card_pos.mpr ⟨_,self_src ht hX⟩
    have hc : 1≤(src t X).card^3 := Nat.one_le_pow 3 _ hp
    calc X ≤ 7524*t := by omega
         _ = (7524*t)*1 := by simp
         _ ≤ 7524*t*(src t X).card^3 := Nat.mul_le_mul_left _ hc

end EsythiumGridCubic

theorem Conjectures.Collatz.GridCubicCount : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let UnitOdd : ℕ → Prop := fun s => 0 < s ∧ s % 2 = 1 ∧ s % 3 ≠ 0; let N : ℕ → ℕ → ℕ := fun t X => cnt X (fun i => (i + 1) % 2 = 1 ∧ R (i + 1) t); ∀ t X : ℕ, UnitOdd t → t ≤ X → X ≤ 7524 * t * (N t X) ^ 3)) := by
  exact EsythiumGridCubic.gridCubicCountFrozen
