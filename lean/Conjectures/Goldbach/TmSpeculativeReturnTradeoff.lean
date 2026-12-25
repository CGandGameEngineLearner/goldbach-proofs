import Mathlib

namespace SpecReturn

abbrev Table (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)

structure Trace {k : ℕ} (M : Table k) (n T : ℕ) where
  q : ℕ → Fin k
  h : ℕ → ℕ
  a : ℕ → ℕ → Bool
  exit : h T = 0
  step : ∀ t : ℕ, t < T →
    1 ≤ h t ∧ h t ≤ n + 1 ∧
    ∃ w r : Bool, M (q t) (a t (h t)) = some (w,r,q (t+1)) ∧
      h (t+1) = (if r then h t + 1 else h t - 1) ∧
      a (t+1) = (fun i => if i = h t then w else a t i)

namespace Trace

variable {k n T U : ℕ} {M : Table k} (F : Trace M n T)

theorem dist {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ T) :
    F.h y + x ≤ F.h x + y ∧ F.h x + x ≤ F.h y + y := by
  induction y, hxy using Nat.le_induction with
  | base => omega
  | succ y hxy ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨_, _, w, r, _, hr, _⟩ := F.step y (by omega)
    split at hr <;> omega

theorem fixed {x y i : ℕ} (hxy : x ≤ y) (hy : y ≤ T)
    (off : ∀ j, x ≤ j → j < y → F.h j ≠ i) : F.a y i = F.a x i := by
  induction y, hxy using Nat.le_induction with
  | base => rfl
  | succ y hxy ih =>
    obtain ⟨_, _, w, r, _, _, ha⟩ := F.step y (by omega)
    simp only [ha, if_neg (Ne.symm (off y hxy (by omega)))]
    exact ih (by omega) (fun j hj hjy => off j hj (by omega))

theorem crossing {x y i : ℕ} (hxy : x ≤ y) (hy : y ≤ T)
    (hx : F.h x ≤ i) (hi : i ≤ F.h y) :
    ∃ j, x ≤ j ∧ j ≤ y ∧ F.h j = i := by
  induction y, hxy using Nat.le_induction with
  | base => exact ⟨x, le_rfl, le_rfl, by omega⟩
  | succ y hxy ih =>
    by_cases h : i ≤ F.h y
    · obtain ⟨j,a,b,c⟩ := ih (by omega) h
      exact ⟨j,a,by omega,c⟩
    have := F.dist (x := y) (y := y+1) (by omega) hy
    exact ⟨y+1,by omega,le_rfl,by omega⟩

theorem agree (G : Trace M n U)
    (hq : F.q 0 = G.q 0) (hh : F.h 0 = G.h 0)
    (ha : ∀ i, i ≠ 1 → F.a 0 i = G.a 0 i)
    {d : ℕ} (hd : d ≤ T) (before : ∀ t, t < d → F.h t ≠ 1) :
    d ≤ U ∧ F.q d = G.q d ∧ F.h d = G.h d ∧
      ∀ i, i ≠ 1 → F.a d i = G.a d i := by
  induction d with
  | zero => exact ⟨by omega, hq, hh, ha⟩
  | succ d ih =>
    obtain ⟨du,qeq,heq,aeq⟩ := ih (by omega) (fun t ht => before t (by omega))
    obtain ⟨fp, _, w,r,fw,fh,fa⟩ := F.step d (by omega)
    have dlt : d < U := by
      by_contra! he
      have de : d = U := by omega
      rw [heq, de, G.exit] at fp
      omega
    obtain ⟨_, _, w',r',gw,gh,ga⟩ := G.step d dlt
    rw [qeq, aeq _ (before d (by omega)), heq, gw] at fw
    simp only [Option.some.injEq, Prod.mk.injEq] at fw
    obtain ⟨ew, er, eq⟩ := fw
    refine ⟨dlt, eq.symm, ?_, ?_⟩
    · rw [fh, gh, heq, er]
    · intro i hi
      simp only [fa, ga, heq, ew, aeq i hi]

theorem straight {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ T)
    (fast : F.h x + y ≤ F.h y + x + 1) :
    ∀ j, x ≤ j → j ≤ y → F.h j = F.h x + (j - x) := by
  intro j hj hjy
  induction j, hj using Nat.le_induction with
  | base => omega
  | succ j hj ih =>
    have hp := ih (by omega)
    have hb := F.dist hjy hy
    obtain ⟨p, _, w,r,_,hr,_⟩ := F.step j (by omega)
    split at hr <;> omega

theorem fresh_right {x t d : ℕ} (hxd : d ≤ x) (hxt : x ≤ t) (ht : t < T)
    (pre : ∀ u, d ≤ u → u < x → F.h u < F.h x)
    (ink : ∀ i, F.h x ≤ i → i ≤ n+1 → F.a d i = true)
    (walk : ∀ i, x ≤ i → i ≤ t → F.h i = F.h x + (i-x)) :
    F.a t (F.h t) = true := by
  have he := walk t hxt le_rfl
  have hc : F.a t (F.h t) = F.a d (F.h t) := by
    apply F.fixed (by omega) (by omega)
    intro u hu hut
    by_cases h : u < x
    · have := pre u hu h
      omega
    · have := walk u (by omega) (by omega)
      omega
  exact hc.trans (ink _ (by omega) (F.step t ht).2.1)

theorem no_repeat {x y d : ℕ} (hxd : d ≤ x) (hxy : x < y) (hy : y ≤ T)
    (pre : ∀ u, d ≤ u → u < x → F.h u < F.h x)
    (ink : ∀ i, F.h x ≤ i → i ≤ n+1 → F.a d i = true)
    (fast : F.h x + y ≤ F.h y + x + 1) :
    F.q x ≠ F.q y := by
  intro bad
  have go : ∀ j, y ≤ j → j ≤ T →
      F.q (x + (j-y)) = F.q j ∧
      ∀ i, x ≤ i → i ≤ j → F.h i = F.h x + (i-x) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      exact ⟨by simpa using bad, F.straight (by omega) hy fast⟩
    | succ j hj ih =>
      intro hjt
      obtain ⟨qe, walk⟩ := ih (by omega)
      let r := x + (j-y)
      have hr : x ≤ r := by unfold r; omega
      have rj : r < j := by unfold r; omega
      change F.q r = F.q j at qe
      have ar := F.fresh_right hxd hr (by omega : r < T) pre ink
        (fun i hi hir => walk i hi (by omega))
      have aj := F.fresh_right hxd (by omega : x ≤ j) (by omega) pre ink walk
      obtain ⟨_,_,w,dir,tr,dr,_⟩ := F.step r (by omega)
      obtain ⟨_,_,u,dir',tj,dj,_⟩ := F.step j (by omega)
      rw [qe, ar] at tr
      rw [aj, tr] at tj
      simp only [Option.some.injEq, Prod.mk.injEq] at tj
      have r0 := walk r hr (by omega)
      have r1 := walk (r+1) (by omega) (by omega)
      have j0 := walk j (by omega) le_rfl
      have pos := (F.step r (by omega)).1
      have right : dir = true := by
        split at dr <;> first | assumption | omega
      rw [← tj.2.1, right, if_pos rfl] at dj
      refine ⟨?_, ?_⟩
      · rw [show x + (j+1-y) = r+1 by unfold r; omega]
        exact tj.2.2
      · intro i hxi hij
        by_cases hi : i ≤ j
        · exact walk i hxi hi
        · rw [show i = j+1 by omega]
          omega
  have hh := (go T hy le_rfl).2 T (by omega) le_rfl
  rw [F.exit] at hh
  omega

theorem first_one (hn : 3 ≤ n) (h0 : F.h 0 = n) (h1 : F.h 1 = n+1)
    (h2 : F.h 2 = n) (hT : 2 ≤ T) :
    ∃ d, n+1 ≤ d ∧ d ≤ T ∧ F.h d = 1 ∧ ∀ t, t < d → F.h t ≠ 1 := by
  have ex : ∃ t, t ≤ T ∧ F.h t ≤ 1 := ⟨T,le_rfl,by rw [F.exit]; omega⟩
  let d := Nat.find ex
  have hd : d ≤ T ∧ F.h d ≤ 1 := Nat.find_spec ex
  have prev : ∀ t, t < d → 1 < F.h t := by
    intro t ht
    have hh := Nat.find_min ex ht
    change ¬(t ≤ T ∧ F.h t ≤ 1) at hh
    omega
  have d2 : 2 < d := by
    by_contra! he
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with h|h|h <;>
      rw [h] at hd <;> omega
  have hd1 := prev (d-1) (by omega)
  have d1 := F.dist (x := d-1) (by omega) hd.1
  have d0 := F.dist (x := 2) (by omega) hd.1
  exact ⟨d,by omega,hd.1,by omega,fun t ht => ne_of_gt (prev t ht)⟩

theorem first_visit {d v i : ℕ} (hdv : d ≤ v) (hv : v ≤ T)
    (hdi : F.h d ≤ i) (hiv : i ≤ F.h v) :
    ∃ t, d ≤ t ∧ t ≤ v ∧ F.h t = i ∧
      ∀ u, d ≤ u → u < t → F.h u < i := by
  have ex : ∃ t, d ≤ t ∧ t ≤ v ∧ F.h t = i := F.crossing hdv hv hdi hiv
  let t := Nat.find ex
  have spec : d ≤ t ∧ t ≤ v ∧ F.h t = i := Nat.find_spec ex
  refine ⟨t,spec.1,spec.2.1,spec.2.2,?_⟩
  intro u hu hut
  by_contra! h
  obtain ⟨j,hj,hju,he⟩ := F.crossing hu (by omega) hdi h
  exact Nat.find_min ex (show j < t by omega) ⟨hj,by omega,he⟩

theorem cover {d v c lo : ℕ} (hlo : 3 ≤ lo)
    (hd : n+1 ≤ d) (hdv : d ≤ v) (hv : v ≤ T)
    (hd1 : F.h d = 1) (hv1 : F.h v = n+1)
    (ink : ∀ i, lo ≤ i → i ≤ n+1 → F.a d i = true)
    (ht : T ≤ 3*n+2+2*c) (many : k*(c+1) ≤ n+2-lo) :
    k*(c+1) = n+2-lo ∧
    ∀ (q : Fin k) (j : ℕ), j ≤ c →
      ∃ y, d ≤ y ∧ y ≤ v ∧ lo ≤ F.h y ∧ F.q y = q ∧ F.a y (F.h y) = true ∧
        n + F.h y + 2*j ≤ y ∧ y ≤ n + F.h y + 2*j + 1 := by
  let A := Fin (n+2-lo)
  have hit : ∀ i : A, ∃ t, d ≤ t ∧ t ≤ v ∧ F.h t = lo+i.val ∧
        ∀ u, d ≤ u → u < t → F.h u < lo+i.val := by
    intro i
    have ii := i.isLt
    exact F.first_visit hdv hv (by omega) (by omega)
  choose f hf using hit
  have bounds : ∀ i : A, n+F.h (f i) ≤ f i ∧ f i ≤ n+F.h (f i)+2*c := by
    intro i
    obtain ⟨a,b,e,_⟩ := hf i
    have r1 := F.dist a (by omega)
    have r2 := F.dist b hv
    have r3 := F.dist hv le_rfl
    have := F.exit
    omega
  let pack : A → Fin k × Fin (c+1) := fun i =>
    (F.q (f i), ⟨(f i - (n+F.h (f i)))/2, by have := bounds i; omega⟩)
  have diff : ∀ i j : A, i.val < j.val → pack i ≠ pack j := by
    intro i j ij eq
    obtain ⟨di,iv,ei,pi⟩ := hf i
    obtain ⟨dj,jv,ej,pj⟩ := hf j
    have tf : f i < f j := by
      by_contra! ge
      rcases eq_or_lt_of_le ge with he|hl
      · rw [he] at ej
        omega
      · have := pi (f j) dj hl
        omega
    have eqh : (f i - (n+F.h (f i)))/2 = (f j - (n+F.h (f j)))/2 :=
      congrArg (fun z : Fin k × Fin (c+1) => z.2.val) eq
    have bi := bounds i
    have bj := bounds j
    apply F.no_repeat di tf (by omega)
      (fun u hu hut => by have := pi u hu hut; omega)
      (fun l hl hln => ink l (by omega) hln) (by omega)
    exact congrArg Prod.fst eq
  have inj : Function.Injective pack := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact (diff i j lt eq).elim
    · exact Fin.ext e
    · exact (diff j i gt eq.symm).elim
  have bound := Fintype.card_le_of_injective pack inj
  simp only [A, Fintype.card_prod, Fintype.card_fin] at bound
  have all : Function.Surjective pack := by
    apply ((Fintype.bijective_iff_injective_and_card pack).mpr ⟨inj,?_⟩).2
    simp only [A, Fintype.card_prod, Fintype.card_fin]
    omega
  refine ⟨by omega,?_⟩
  intro q j hj
  obtain ⟨i,eq⟩ := all (q,⟨j,by omega⟩)
  obtain ⟨di,iv,ei,pi⟩ := hf i
  have eqh : (f i - (n+F.h (f i)))/2 = j :=
    congrArg (fun z : Fin k × Fin (c+1) => z.2.val) eq
  have bi := bounds i
  refine ⟨f i,di,iv,by omega,congrArg Prod.fst eq,?_,by omega,by omega⟩
  have aeq : F.a (f i) (F.h (f i)) = F.a d (F.h (f i)) := by
    apply F.fixed di (by omega)
    intro u hu hut
    have := pi u hu hut
    omega
  have ii := i.isLt
  exact aeq.trans (ink _ (by omega) (by omega))

theorem left_rule {t : ℕ} (ht : t < T) (dir : F.h (t+1) < F.h t) :
    M (F.q t) (F.a t (F.h t)) = some (F.a (t+1) (F.h t), false, F.q (t+1)) := by
  obtain ⟨_, _, w, r, hm, hr, ha⟩ := F.step t ht
  cases r
  · simp only [hm, ha, if_pos]
  · simp at hr
    omega

theorem early_mark {d : ℕ} (hn : 3 ≤ n)
    (h0 : F.h 0 = n) (h1 : F.h 1 = n+1) (h2 : F.h 2 = n)
    (init : F.a 0 = fun i => if i = 1 then false else decide (3 ≤ i ∧ i ≤ n))
    (spec : F.a 2 (n+1) = true)
    (dlo : n+1 ≤ d) (dhi : d ≤ n+2) (dt : d ≤ T) (endp : F.h d = 1)
    (marked : F.a d n = true)
    (marked' : F.a d (n-1) = decide (3 ≤ n-1))
    (small : k ≤ n-1) :
    ∃ q z : Fin k, M q true = some (true,false,z) := by
  have drop : ∀ t : ℕ, 2 ≤ t → t < d → F.h (t+1) = F.h t - 1 := by
    intro t ht htd
    have a := F.dist (x := 2) ht (by omega)
    have b := F.dist (x := t+1) (by omega) dt
    obtain ⟨p, _, w,r,_,hr,_⟩ := F.step t (by omega)
    split at hr <;> omega
  have h3 : F.h 3 = n-1 := by
    exact (drop 2 le_rfl (by omega)).trans (congrArg (fun u : ℕ => u-1) h2)
  have h4 : F.h 4 = n-2 := by
    change F.h (3+1) = n-2
    rw [drop 3 (by omega) (by omega), h3]
    omega
  have stay : F.a 3 n = true := by
    rw [← marked]
    symm
    apply F.fixed (by omega) dt
    intro j hj hjd
    have := F.dist (x := j) (by omega) dt
    by_cases eq : j = 3
    · rw [eq]; omega
    omega
  have stay' : F.a 4 (n-1) = decide (3 ≤ n-1) := by
    rw [← marked']
    symm
    apply F.fixed (by omega) dt
    intro j hj hjd
    have := F.dist (x := j) (by omega) dt
    by_cases eq : j = 4
    · rw [eq]; omega
    omega
  have old : F.a 3 (n-1) = decide (3 ≤ n-1) := by
    have eq : F.a 3 (n-1) = F.a 0 (n-1) := by
      apply F.fixed (by omega) (by omega)
      intro j _ hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h|h|h <;> rw [h] <;> omega
    simp only [eq, init, if_neg (show n-1 ≠ 1 by omega), and_iff_left (show n-1 ≤ n by omega)]
  have tr3 := F.left_rule (t := 3) (by omega) (by change F.h 4 < F.h 3; omega)
  rw [h3, old, stay'] at tr3
  by_cases hn' : 3 ≤ n-1
  · simp only [decide_eq_true hn'] at tr3
    exact ⟨F.q 3,F.q 4,tr3⟩
  simp only [decide_eq_false hn'] at tr3
  have tr2 := F.left_rule (t := 2) (by omega) (by change F.h 3 < F.h 2; omega)
  rw [h2, stay] at tr2
  cases hread : F.a 2 n with
  | true =>
    rw [hread] at tr2
    exact ⟨F.q 2,F.q 3,tr2⟩
  | false =>
    rw [hread] at tr2
    have tr1 := F.left_rule (t := 1) (by omega) (by change F.h 2 < F.h 1; omega)
    have blank : F.a 1 (n+1) = false := by
      have eq : F.a 1 (n+1) = F.a 0 (n+1) := by
        apply F.fixed (by omega) (by omega)
        intro j _ hj
        rw [show j = 0 by omega]
        omega
      simp [eq, init, show n+1 ≠ 1 by omega]
    rw [h1, blank, spec] at tr1
    have n23 : F.q 2 ≠ F.q 3 := by
      intro eq
      rw [eq, tr3] at tr2
      cases tr2
    have n13 : F.q 1 ≠ F.q 3 := by
      intro eq
      rw [eq, tr3] at tr1
      cases tr1
    have n12 : F.q 1 ≠ F.q 2 := by
      intro eq
      rw [eq, tr2] at tr1
      simp only [Option.some.injEq, Prod.mk.injEq] at tr1
      exact n23 tr1.2.2.symm
    omega

theorem late_impossible {v c y : ℕ} {z : Fin k}
    (yv : y ≤ v) (vt : v ≤ T) (hv : F.h v = n+1)
    (hy : 3 ≤ F.h y) (atY : F.a y (F.h y) = true)
    (rule : M (F.q y) true = some (true,false,z))
    (late : n+F.h y+2*c ≤ y) (ht : T ≤ 3*n+2+2*c)
    (blank : F.a T (n+1) = false) : False := by
  have he := F.exit
  have yt : y < T := by
    by_contra! h
    rw [show y = T by omega, he] at hy
    omega
  obtain ⟨_, cap, w,r,hm,hr,ha⟩ := F.step y yt
  rw [atY, rule] at hm
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  rw [← hm.2.1, if_neg (by decide : false ≠ true)] at hr
  have top : F.h y = n+1 := by
    rcases eq_or_lt_of_le yv with eq|lt
    · rw [eq,hv]
    have up := F.dist (x := y+1) (by omega) vt
    have down := F.dist vt le_rfl
    omega
  have eq : F.a T (n+1) = F.a (y+1) (n+1) := by
    apply F.fixed (by omega) le_rfl
    intro j hj hjt
    have := F.dist (x := j) (y := T) (by omega) le_rfl
    omega
  simp only [eq, ha, top, if_pos, ← hm.1] at blank
  cases blank

theorem tradeoff (G : Trace M n U) {c : ℕ} (hn : 3 ≤ n)
    (h0 : F.h 0 = n) (h1 : F.h 1 = n+1) (h2 : F.h 2 = n) (t2 : 2 ≤ T)
    (init : F.a 0 = fun i => if i = 1 then false else decide (3 ≤ i ∧ i ≤ n))
    (spec : F.a 2 (n+1) = true)
    (blank : F.a T (n+1) = false)
    (joint : F.q 0 = G.q 0) (start : F.h 0 = G.h 0)
    (same : ∀ i, i ≠ 1 → F.a 0 i = G.a 0 i)
    (done : G.a U = fun i => if i = n+1 then true else decide (3 ≤ i ∧ i ≤ n))
    (ht : T ≤ 3*n + 2 + 2*c) : 3*n+2 ≤ U+2*k*(c+1) := by
  by_contra! short
  rw [Nat.mul_assoc] at short
  obtain ⟨d,hd,dt,hd1,pre⟩ := F.first_one hn h0 h1 h2 t2
  obtain ⟨du,_,he,ae⟩ := F.agree G joint start same dt pre
  have gd : G.h d = 1 := he.symm.trans hd1
  let L := n+1-k*(c+1)
  have low : ∀ t, d ≤ t → t ≤ U → G.h t < L := by
    intro t hdt htu
    have up := G.dist hdt htu
    have down := G.dist htu le_rfl
    have := G.exit
    unfold L
    omega
  have lo2 : 2 ≤ L := by have := low d le_rfl du; omega
  have rest : ∀ i, L ≤ i →
      F.a d i = (if i=n+1 then true else decide (3 ≤ i ∧ i ≤ n)) := by
    intro i hi
    rw [ae i (by omega)]
    have eq : G.a U i = G.a d i := by
      apply G.fixed du le_rfl
      intro j hj hjU
      have := low j hj (by omega)
      omega
    rw [← eq, done]
  have spec' : F.a d (n+1) = true := by
    rw [rest _ (by unfold L; omega), if_pos rfl]
  have ret : ∃ v, d ≤ v ∧ v ≤ T ∧ F.h v = n+1 := by
    by_contra! no
    have eq : F.a T (n+1) = F.a d (n+1) :=
      F.fixed dt le_rfl (fun j hj hjT => no j hj (by omega))
    rw [blank,spec'] at eq
    cases eq
  obtain ⟨v,dv,vt,hv⟩ := ret
  have ink : ∀ i, max 3 L ≤ i → i ≤ n+1 → F.a d i = true := by
    intro i hi hi'
    rw [rest _ (by omega)]
    split
    · rfl
    · exact decide_eq_true (by omega)
  obtain ⟨size,surj⟩ := F.cover (by omega : 3 ≤ max 3 L) hd dv vt hd1 hv ink ht
    (by unfold L at *; omega)
  have lex : L = 2 := by unfold L at *; omega
  obtain ⟨x,dx,xv,_,_,_,_,bx⟩ := surj (F.q 0) 0 (by omega)
  have dhi : d ≤ n+2 := by
    have := F.dist dx (by omega)
    omega
  have mark : F.a d n = true := ink _ (by omega) (by omega)
  have prev : F.a d (n-1) = decide (3 ≤ n-1) := by
    rw [rest _ (by omega)]
    simp only [if_neg (show n-1 ≠ n+1 by omega), and_iff_left (show n-1 ≤ n by omega)]
  have small : k ≤ n-1 := by
    rw [Nat.mul_add, Nat.mul_one] at size
    omega
  obtain ⟨q,z,rule⟩ := F.early_mark hn h0 h1 h2 init spec hd dhi dt hd1 mark prev small
  obtain ⟨y,_,yv,hy,qe,ay,late,_⟩ := surj q c le_rfl
  apply F.late_impossible yv vt hv (by omega) ay (z := z) _ late ht blank
  rw [qe,rule]

end Trace
end SpecReturn

theorem Conjectures.Goldbach.TmSpeculativeReturnTradeoff : (
by
  exact
    let Tape := ℕ → Bool
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (n : ℕ) (b : Bool) (T : ℕ) =>
      ∃ (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
        q 0 = s ∧ h 0 = n ∧ a 0 = (fun i => if i = 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧ h T = 0 ∧
        2 ≤ T ∧ h 1 = n + 1 ∧ h 2 = n ∧ a 2 (n + 1) = true ∧
        a T = (fun i => if i = n + 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n + 1 ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
            h (t+1) = (if r then h t + 1 else h t - 1) ∧
            a (t+1) = (fun i => if i = h t then w else a t i))
    ∀ (k : ℕ) (M : Tab k) (s : Fin k) (n c T U : ℕ), 3 ≤ n →
      run k M s n false T → run k M s n true U →
      T ≤ 3*n + 2 + 2*c → 3*n + 2 ≤ U + 2*k*(c+1)
) := by
  dsimp only
  intro k M s n c T U hn hf hg ht
  obtain ⟨q,h,a,hq,h0,ha,he,t2,h1,h2,hs,ho,step⟩ := hf
  obtain ⟨q',h',a',hq',h0',ha',he',_,_,_,_,ho',step'⟩ := hg
  let F : SpecReturn.Trace M n T := ⟨q,h,a,he,step⟩
  let G : SpecReturn.Trace M n U := ⟨q',h',a',he',step'⟩
  apply F.tradeoff G hn h0 h1 h2 t2 ha hs _ (hq.trans hq'.symm)
    (h0.trans h0'.symm) _ ho' ht
  · change a T (n+1) = false
    rw [ho]
    simp
  · intro i hi
    change a 0 i = a' 0 i
    simp [ha, ha', hi]

