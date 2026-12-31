import Mathlib

theorem Conjectures.Cuts.Refutef71728b3748ba55cbcdaa968 : ¬ (by
  classical
  exact ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let realS := fun s : Y => ∃ h ∈ H, fit s h
    let score := fun (l : ℕ) (w : Y → F → ℝ) (s : Y) =>
      ∑ V ∈ s.powerset.filter (fun V => V.card ≤ l),
        ∑ h, if fit s h then w V h else 0
    let W := fun (l : ℕ) (w : Y → F → ℝ) =>
      (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
      ∀ s, realS s → (1:ℝ) ≤ score l w s
    let live := fun (U : Y) (h : F) => ∃ w, W k w ∧ 0 < w U h
    let tight := fun s : Y => realS s ∧ ∀ w, W k w → score k w s = 1
    let K := fun (U : Y) (h : F) => Finset.univ.filter fun z : X × Bool =>
      ∃ s, (tight s ∧ U ⊆ s ∧ fit s h) ∧ z ∈ s
    let err := fun (s : Y) (f : F) => s.filter fun z => f z.1 ≠ z.2
    let stable := fun c : Y → Y => ∀ s, realS s → c s ⊆ s ∧
      ∀ t, c s ⊆ t → t ⊆ s → c t = c s
    let J := fun s L : Y => s.filter fun z => (z.1,!z.2) ∈ L
    (∃ w, W k w) → (¬∃ w, W (k-1) w) →
    ∃ (c : Y → Y) (v : Y → F) (U : Y → Y) (h : Y → F), stable c ∧
      (∀ s, realS s → U (c s) ⊆ c s ∧ (U (c s)).card ≤ k ∧ live (U (c s)) (h (c s))) ∧
      ∀ s, realS s → (c s ∪ err s (v (c s)) ∪ J s (K (U (c s)) (h (c s)))).card ≤ b*d) := by
  classical
  intro contra
  obtain ⟨b,hb,hclaim⟩ := contra 1 (by decide)
  have takeClaim :
    ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ 1*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let realS := fun s : Y => ∃ h ∈ H, fit s h
    let score := fun (l : ℕ) (w : Y → F → ℝ) (s : Y) =>
      ∑ V ∈ s.powerset.filter (fun V => V.card ≤ l),
        ∑ h, if fit s h then w V h else 0
    let W := fun (l : ℕ) (w : Y → F → ℝ) =>
      (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
      ∀ s, realS s → (1:ℝ) ≤ score l w s
    let live := fun (U : Y) (h : F) => ∃ w, W k w ∧ 0 < w U h
    let tight := fun s : Y => realS s ∧ ∀ w, W k w → score k w s = 1
    let K := fun (U : Y) (h : F) => Finset.univ.filter fun z : X × Bool =>
      ∃ s, (tight s ∧ U ⊆ s ∧ fit s h) ∧ z ∈ s
    let err := fun (s : Y) (f : F) => s.filter fun z => f z.1 ≠ z.2
    let stable := fun c : Y → Y => ∀ s, realS s → c s ⊆ s ∧
      ∀ t, c s ⊆ t → t ⊆ s → c t = c s
    let J := fun s L : Y => s.filter fun z => (z.1,!z.2) ∈ L
    (∃ w, W k w) → (¬∃ w, W (k-1) w) →
    ∃ (c : Y → Y) (v : Y → F) (U : Y → Y) (h : Y → F), stable c ∧
      (∀ s, realS s → U (c s) ⊆ c s ∧ (U (c s)).card ≤ k ∧ live (U (c s)) (h (c s))) ∧
      ∀ s, realS s → (c s ∪ err s (v (c s)) ∪ J s (K (U (c s)) (h (c s)))).card ≤ b*d := by
    intro X inst dec
    have deq : dec = Classical.typeDecidableEq X := Subsingleton.elim _ _
    subst dec
    exact hclaim X
  let n := 8*b+5
  let m := 3*b+1
  have hn : 5 ≤ n := by unfold n; omega
  have hm : 0 < m := by unfold m; omega
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  let X := Fin n × Fin m
  let nxt (i : Fin n) : Fin n := i + 1
  let H : Set (X → Bool) := {h |
      (∀ x, h x = true) ∨
      (∃ i : Fin n, ∀ x, h x = true ↔ x.1 = i) ∨
      (∃ i : Fin n, ∀ x, h x = true ↔ x.1 = i ∨ x.1 = nxt i)}
  let d := 3
  let k := 1
  let Y := Finset (X × Bool)
  let F := X → Bool
  let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
  let realS := fun s : Y => ∃ h ∈ H, fit s h
  let score := fun (l : ℕ) (w : Y → F → ℝ) (s : Y) =>
    ∑ V ∈ s.powerset.filter (fun V => V.card ≤ l),
      ∑ h, if fit s h then w V h else 0
  let W := fun (l : ℕ) (w : Y → F → ℝ) =>
    (∀ V h, 0 ≤ w V h) ∧ (∀ V, ∑ h, w V h = 1) ∧
    ∀ s, realS s → (1:ℝ) ≤ score l w s
  let live := fun (U : Y) (h : F) => ∃ w, W k w ∧ 0 < w U h
  let tight := fun s : Y => realS s ∧ ∀ w, W k w → score k w s = 1
  let K := fun (U : Y) (h : F) => Finset.univ.filter fun z : X × Bool =>
    ∃ s, (tight s ∧ U ⊆ s ∧ fit s h) ∧ z ∈ s
  let err := fun (s : Y) (f : F) => s.filter fun z => f z.1 ≠ z.2
  let stable := fun c : Y → Y => ∀ s, realS s → c s ⊆ s ∧
    ∀ t, c s ⊆ t → t ⊆ s → c t = c s
  let J := fun s L : Y => s.filter fun z => (z.1,!z.2) ∈ L
  have hvc : ∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U,h x=z x) → U.card ≤ d := by
    intro U sh
    have inj : Set.InjOn (fun x : X => x.1) (U : Set X) := by
      intro x hx y hy e
      obtain ⟨f,hf,h⟩ := sh (fun t => decide (t = x))
      have a : f x = true := by simpa using h x hx
      have z : f y = true := by
        change x.1 = y.1 at e
        rcases hf with g|⟨i,g⟩|⟨i,g⟩
        · exact g y
        · exact (g y).mpr (e ▸ (g x).mp a)
        rw [g y,← e]
        exact (g x).mp a
      exact (of_decide_eq_true ((h y hy).symm.trans z)).symm
    by_cases ne : U.Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨f,hf,h⟩ := sh (fun y => decide (y ≠ x))
      have fx : f x = false := by simpa using h x hx
      have yes (y : X) (hy : y ∈ U.erase x) : f y = true := by
        obtain ⟨e,z⟩ := Finset.mem_erase.mp hy
        simpa [e] using h y z
      have few : ((U.erase x).image (fun y : X => y.1)).card ≤ 2 := by
        rcases hf with g|⟨i,g⟩|⟨i,g⟩
        · exact (Bool.false_ne_true (fx.symm.trans (g x))).elim
        · have sub : (U.erase x).image (fun y : X => y.1) ⊆ {i} := by
            intro j hj
            obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_singleton.mpr ((g y).mp (yes y hy))
          exact (Finset.card_le_card sub).trans (by simp)
        have sub : (U.erase x).image (fun y : X => y.1) ⊆ {i,nxt i} := by
          intro j hj
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
          simpa using (g y).mp (yes y hy)
        exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by simp))
      rw [Finset.card_image_iff.mpr (inj.mono (Finset.erase_subset x U)),Finset.card_erase_of_mem hx] at few
      dsimp [d]
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    simp
  have hcount : 2*n+1 ≤ (Finset.univ.filter fun f : F => f ∈ H).card := by
    let idx := Option (Fin n × Bool)
    let gen : idx → F := fun a x => match a with
      | none => true
      | some (i,Bool.false) => decide (x.1 = i)
      | some (i,Bool.true) => decide (x.1 = i ∨ x.1 = nxt i)
    have good (z : idx) : gen z ∈ H := by
      rcases z with _|⟨i,_|_⟩
      · exact Or.inl fun x => rfl
      · exact Or.inr (Or.inl ⟨i,fun x => by simp [gen]⟩)
      exact Or.inr (Or.inr ⟨i,fun x => by simp [gen]⟩)
    have nextval (i : Fin n) : (nxt i).val = if i.val + 1 < n then i.val + 1 else 0 := by
      dsimp [nxt]
      rw [Fin.val_add,Fin.val_one']
      rw [Nat.mod_eq_of_lt (show 1<n by omega)]
      split
      · exact Nat.mod_eq_of_lt (by assumption)
      rw [show i.val + 1 = n by omega,Nat.mod_self]
    have diff (i : Fin n) : i ≠ nxt i := by
      intro e
      have z := congrArg Fin.val e
      rw [nextval] at z
      split_ifs at z <;> omega
    have diff2 (i : Fin n) : i ≠ nxt (nxt i) := by
      intro e
      have z := congrArg Fin.val e
      rw [nextval,nextval] at z
      split_ifs at z <;> omega
    let pt := fun i : Fin n => ((i,0) : X)
    have notall (i : Fin n) (b : Bool) : gen none ≠ gen (some (i,b)) := by
      intro e
      have z := congrFun e (pt (nxt (nxt i)))
      cases b <;> simp [gen,pt,(diff2 i).symm,(diff (nxt i)).symm] at z
    have inj : Function.Injective gen := by
      intro a b e
      rcases a with _|⟨i,u⟩ <;> rcases b with _|⟨j,v⟩
      · rfl
      · exact (notall j v e).elim
      · exact (notall i u e.symm).elim
      have eq (x : Fin n) := congrFun e (pt x)
      have ij : i=j ∨ i=nxt j := by
        have z := eq i
        cases u <;> cases v <;> simp [gen,pt] at z <;> tauto
      have ji : j=i ∨ j=nxt i := by
        have z := (eq j).symm
        cases u <;> cases v <;> simp [gen,pt] at z <;> tauto
      have same : i=j := by
        rcases ij with a|a
        · exact a
        rcases ji with b|b
        · exact b.symm
        rw [b] at a
        exact (diff2 i a).elim
      subst j
      have z := eq (nxt i)
      cases u <;> cases v <;> simp [gen,pt,(diff i).symm] at z ⊢
    have sub : Finset.univ.image gen ⊆ Finset.univ.filter (fun f : F => f ∈ H) := by
      intro f hf
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good z⟩
    apply le_trans _ (Finset.card_le_card sub)
    rw [Finset.card_image_of_injective _ inj]
    simp [idx,Fintype.card_prod,mul_comm]
  have hw : ∃ w, W k w := by
    let D : Y → F := fun U x => decide (U = ∅ ∨
      ∃ z ∈ U, if z.2 then (x.1=z.1.1 ∨ x.1=nxt z.1.1) else nxt x.1=z.1.1)
    have D0 (x : X) : D ∅ x = true := by simp [D,Y]
    have Dp (x y : X) : D {(x,true)} y = true ↔ y.1=x.1 ∨ y.1=nxt x.1 := by simp [D,Y]
    have Dn (x y : X) : D {(x,false)} y = true ↔ nxt y.1=x.1 := by simp [D,Y]
    have inj : Function.Injective nxt := fun _ _ h => add_right_cancel h
    have cover : ∀ s, realS s → ∃ U ⊆ s, U.card ≤ k ∧ fit s (D U) := by
      rintro s ⟨f,hf,hfit⟩
      have same : ∀ x y : X, x.1=y.1 → f x=f y := by
        intro x y hxy
        apply Bool.eq_iff_iff.mpr
        rcases hf with h|⟨i,hi⟩|⟨i,hi⟩
        · simp [h]
        · simp only [hi,hxy]
        · simp only [hi,hxy]
      have pos : ∀ x : X, (x,true) ∈ s → f x=true := fun x hx => hfit _ hx
      have neg : ∀ x : X, (x,false) ∈ s → f x=false := fun x hx => hfit _ hx
      let bad := fun i : Fin n => ∃ x : X, (x,false) ∈ s ∧ x.1=i
      by_cases hp : ∃ x : X, (x,true) ∈ s
      · obtain ⟨x,hx⟩ := hp
        have one : ∀ x : X, (x,true) ∈ s → (∀ y : X, (y,true) ∈ s → y.1=x.1) →
            ∃ U ⊆ s, U.card ≤ k ∧ fit s (D U) := by
          intro z hz hzall
          have base : ∀ y : X, (y,false) ∈ s → y.1 ≠ z.1 := by
            intro y hy he
            exact Bool.false_ne_true ((neg y hy).symm.trans ((same y z he).trans (pos z hz)))
          by_cases hh : bad (nxt z.1)
          · obtain ⟨a,ha,hea⟩ := hh
            refine ⟨{(a,false)},Finset.singleton_subset_iff.mpr ha,by simp [k,Y],?_⟩
            rintro ⟨y,b⟩ hy
            apply Bool.eq_iff_iff.mpr
            rw [Dn,hea,inj.eq_iff]
            cases b
            · simp [base _ hy]
            · simp [hzall _ hy]
          · refine ⟨{(z,true)},Finset.singleton_subset_iff.mpr hz,by simp [k,Y],?_⟩
            rintro ⟨y,b⟩ hy
            apply Bool.eq_iff_iff.mpr
            rw [Dp]
            cases b
            · have hne : y.1 ≠ nxt z.1 := fun he => hh ⟨y,hy,he⟩
              simp [base _ hy,hne]
            · simp [hzall _ hy]
        rcases hf with hall|⟨i,hi⟩|⟨i,hi⟩
        · exact ⟨∅,Finset.empty_subset _,by simp [k,Y],fun z hz =>
            (D0 _).trans ((hall _).symm.trans (hfit _ hz))⟩
        · exact one x hx fun y hy => ((hi y).mp (pos y hy)).trans ((hi x).mp (pos x hx)).symm
        · by_cases ha : ∃ a : X, (a,true) ∈ s ∧ a.1=i
          · obtain ⟨a,ha,hea⟩ := ha
            refine ⟨{(a,true)},Finset.singleton_subset_iff.mpr ha,by simp [k,Y],?_⟩
            intro z hz
            rw [← hfit z hz]
            apply Bool.eq_iff_iff.mpr
            rw [Dp,hea,hi]
          · have hnext : ∀ z : X, (z,true) ∈ s → z.1=nxt i := by
              intro z hz
              exact ((hi z).mp (pos z hz)).resolve_left fun h => ha ⟨z,hz,h⟩
            exact one x hx fun y hy => (hnext y hy).trans (hnext x hx).symm
      · by_cases hn' : ∃ z : X, (z,false) ∈ s
        · obtain ⟨z,hz⟩ := hn'
          obtain ⟨i,hi⟩ : ∃ i : Fin n, ¬bad i := by
            obtain ⟨i,hi⟩ : ∃ i : Fin n, ∀ y : X, y.1=i → f y=true := by
              rcases hf with ha|⟨i,hi⟩|⟨i,hi⟩
              · exact ⟨0,fun y _ => ha y⟩
              · exact ⟨i,fun y h => (hi _).mpr h⟩
              · exact ⟨i,fun y h => (hi _).mpr (Or.inl h)⟩
            exact ⟨i,by rintro ⟨y,hy,he⟩; exact Bool.false_ne_true ((neg y hy).symm.trans (hi y he))⟩
          obtain ⟨j,hj,hnj⟩ : ∃ j, ¬bad j ∧ bad (nxt j) := by
            by_contra! hc
            letI : AddMonoidWithOne (Fin n) := Fin.instAddMonoidWithOne n
            have hstep : ∀ l : ℕ, ¬bad (i + (l : Fin n)) := by
              intro l
              induction l with
              | zero => simpa using hi
              | succ l ih => simpa [nxt,add_assoc] using hc _ ih
            have he : i + (((z.1 - i).val : ℕ) : Fin n) = z.1 := by
              simp
            exact hstep (z.1 - i).val ⟨z,hz,he.symm⟩
          obtain ⟨a,ha,hea⟩ := hnj
          refine ⟨{(a,false)},Finset.singleton_subset_iff.mpr ha,by simp [k,Y],?_⟩
          rintro ⟨y,b⟩ hy
          cases b
          · apply Bool.eq_false_iff.mpr
            exact fun h => hj ⟨y,hy,inj (((Dn _ _).mp h).trans hea)⟩
          · exact (hp ⟨y,hy⟩).elim
        · refine ⟨∅,Finset.empty_subset _,by simp [k,Y],?_⟩
          rintro ⟨y,b⟩ hy
          cases b
          · exact (hn' ⟨y,hy⟩).elim
          · exact D0 _
    let w := fun U h => if h=D U then (1:ℝ) else 0
    have nn : ∀ U h, 0 ≤ w U h := fun U h => by dsimp [w]; split <;> norm_num
    refine ⟨w,nn,fun U => by simp [w],?_⟩
    intro s hs
    obtain ⟨U,hu,hk,hfit⟩ := cover s hs
    dsimp only [score]
    refine le_trans ?_ (Finset.single_le_sum
      (fun V _ => Finset.sum_nonneg (fun h _ => by split; exact nn V h; exact le_rfl))
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,hk⟩))
    refine le_trans ?_ (Finset.single_le_sum
      (fun h _ => by split; exact nn U h; exact le_rfl) (Finset.mem_univ (D U)))
    simp [hfit,w]
  have pair (C : Fin n → Finset (Fin n)) (hc : ∀ i, (C i).card ≤ b*d) :
      ∃ i j : Fin n, i ≠ j ∧ j ∉ C i ∧ i ∉ C j := by
    by_contra missing
    let f (i j : Fin n) : ℕ := if j ∈ C i then 1 else 0
    have le (i j : Fin n) : 1 ≤ f i j + f j i + (if i=j then 1 else 0) := by
      by_cases h : i=j
      · simp [h]
      by_cases h1 : j ∈ C i
      · simp [f,h1,h] <;> omega
      have h2 : i ∈ C j := by by_contra h2; exact missing ⟨i,j,h,h1,h2⟩
      simp [f,h2,h] <;> omega
    have up : (∑ i, ∑ j, f i j) ≤ n * (b*d) := by
      calc
        _ ≤ ∑ _i : Fin n, b*d := by
          apply Finset.sum_le_sum
          intro i _
          simpa [f] using hc i
        _ = _ := by simp
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => le i j))
    have sw : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
    simp only [Finset.sum_add_distrib,sw] at h
    have hh : n*n ≤ (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j) + n := by simpa using h
    have lt : b*d+b*d+1 < n := by unfold d n; omega
    have lt' := Nat.mul_lt_mul_of_pos_left lt (show 0<n by omega)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at lt'
    omega
  have sameVal (f : F) (hf : f ∈ H) (x y : X) (hxy : x.1 = y.1) : f x = f y := by
    apply Bool.eq_iff_iff.mpr
    rcases hf with ha | ⟨i,hi⟩ | ⟨i,hi⟩
    · simp [ha]
    · simp only [hi,hxy]
    · simp only [hi,hxy]
  have transverse (e : Fin n → Fin m) :
      let B : Finset X := Finset.univ.image fun i => (i,e i)
      let R := fun f : F => B.image fun x => (x,f x)
      let M := Finset.univ.filter fun h : F => h ∈ H
      let Q := Finset.univ.filter fun U : Y => U.card ≤ k ∧ ∀ z ∈ U, z.1 ∈ B
      (¬∃ w, W 0 w) ∧
      (∀ f ∈ M, tight (R f)) ∧
      ∀ U ∈ Q, ∀ h, live U h →
        ∃ f ∈ M, U ⊆ R f ∧ fit (R f) h := by
    intro B R M Q
    let key : Option (Fin n × Bool) → Y := fun j => j.elim ∅ fun z => {((z.1,e z.1),z.2)}
    have qq : Q.card ≤ 2*n+1 := by
      have sub : Q ⊆ Finset.univ.image key := by
        intro U hu
        obtain ⟨hu1,hu2⟩ := (Finset.mem_filter.mp hu).2
        by_cases he : U = ∅
        · exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,he.symm⟩
        obtain ⟨z,hz⟩ := Finset.card_eq_one.mp
          (le_antisymm hu1 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)))
        have hz' := hu2 z (by rw [hz]; exact Finset.mem_singleton_self _)
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz'
        refine Finset.mem_image.mpr ⟨some (i,z.2),Finset.mem_univ _,?_⟩
        change ({((i,e i),z.2)} : Y) = U
        rw [hi,hz]
      refine ((Finset.card_le_card sub).trans Finset.card_image_le).trans ?_
      simp [mul_comm]
    have rf (f : F) : fit (R f) f := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
      rfl
    have one (f g : F) (hf : f ∈ M) (hg : g ∈ M) (h : F)
        (fh : fit (R f) h) (gh : fit (R g) h) : f = g := by
      funext x
      let y : X := (x.1,e x.1)
      have hy : y ∈ B := Finset.mem_image.mpr ⟨x.1,Finset.mem_univ _,rfl⟩
      rw [sameVal f (Finset.mem_filter.mp hf).2 x y rfl,
        sameVal g (Finset.mem_filter.mp hg).2 x y rfl]
      exact (fh (y,f y) (Finset.mem_image.mpr ⟨y,hy,rfl⟩)).symm.trans
        (gh (y,g y) (Finset.mem_image.mpr ⟨y,hy,rfl⟩))
    have audit (l : ℕ) (hl : l ≤ 1) (w : Y → F → ℝ) (hw : W l w) :
        l ≠ 0 ∧ (∀ f ∈ M, score l w (R f) = 1) ∧
        ∀ U ∈ Q, ∀ h : F, 0 < w U h → ∃ f ∈ M, U ⊆ R f ∧ fit (R f) h := by
      let E (f : F) := (R f).powerset.filter fun U => U.card ≤ l
      let a (U : Y) (h f : F) := if U ∈ E f ∧ fit (R f) h then w U h else 0
      have qa (f : F) : E f ⊆ Q := by
        intro U hu
        obtain ⟨hu1,hu2⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu2.trans hl,?_⟩
        intro z hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hu1 hz)
        exact hx
      have sc (f : F) : score l w (R f) = ∑ U ∈ Q, ∑ h : F, a U h f := by
        have hh (U : Y) : (∑ h : F, a U h f) =
            if U ∈ E f then (∑ h : F, if fit (R f) h then w U h else 0) else 0 := by
          by_cases hu : U ∈ E f <;> simp [a,hu]
        have he : Q.filter (fun U => U ∈ E f) = E f := by
          ext U
          exact Finset.mem_filter.trans ⟨And.right,fun hu => ⟨qa f hu,hu⟩⟩
        simp_rw [hh]
        rw [← Finset.sum_filter,he]
      have col (U : Y) (h : F) : (∑ f ∈ M, a U h f) ≤ w U h := by
        by_cases hx : ∃ f ∈ M, U ∈ E f ∧ fit (R f) h
        · obtain ⟨f,hf,hu,hh⟩ := hx
          rw [Finset.sum_eq_single_of_mem f hf]
          · simp [a,hu,hh]
          · intro g hg hne
            exact if_neg (fun he => hne (one g f hg hf h he.2 hh))
        · rw [Finset.sum_eq_zero (fun f hf => show a U h f = 0 from
            if_neg (fun he => hx ⟨f,hf,he⟩))]
          exact hw.1 _ _
      have bound (U : Y) : (∑ h : F, ∑ f ∈ M, a U h f) ≤ 1 :=
        (Finset.sum_le_sum (fun h _ => col U h)).trans_eq (hw.2.1 U)
      have low (f : F) (hf : f ∈ M) : 1 ≤ score l w (R f) :=
        hw.2.2 _ ⟨f,(Finset.mem_filter.mp hf).2,rf f⟩
      have eq : (∑ f ∈ M, score l w (R f)) = ∑ U ∈ Q, ∑ h : F, ∑ f ∈ M, a U h f := by
        simp_rw [sc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have count : (∑ _f ∈ M, (1:ℝ)) = ∑ _U ∈ Q, (1:ℝ) := by
        apply le_antisymm
        · exact (Finset.sum_le_sum low).trans (eq.trans_le (Finset.sum_le_sum (fun U _ => bound U)))
        · simpa using (show (Q.card : ℝ) ≤ (M.card : ℝ) by exact_mod_cast qq.trans hcount)
      have sat (U : Y) (hU : U ∈ Q) (h : F) : (∑ f ∈ M, a U h f) = w U h := by
        apply le_antisymm (col U h)
        by_contra! hlt
        have b : (∑ h : F, ∑ f ∈ M, a U h f) < 1 :=
          (Finset.sum_lt_sum (fun g _ => col U g) ⟨h,Finset.mem_univ _,hlt⟩).trans_eq (hw.2.1 U)
        have c := Finset.sum_lt_sum (s := Q) (fun V _ => bound V) ⟨U,hU,b⟩
        exact (not_lt_of_ge (Finset.sum_le_sum low)) (eq.trans_lt (c.trans_eq count.symm))
      refine ⟨?_,?_,?_⟩
      · intro he
        let x : X := (⟨0,by omega⟩, e ⟨0,by omega⟩)
        let t : Y := {(x,false)}
        have ht : t ∈ Q := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,by unfold t k; rw [Finset.card_singleton],?_⟩
          intro z hz
          obtain rfl := Finset.mem_singleton.mp hz
          exact Finset.mem_image.mpr ⟨⟨0,by omega⟩,Finset.mem_univ _,rfl⟩
        have z (h : F) : w t h = 0 := by
          rw [← sat t ht h]
          exact Finset.sum_eq_zero fun f _ => if_neg (fun bad => by
            have := (Finset.mem_filter.mp (show t ∈ E f from bad.1)).2
            unfold t at this; rw [Finset.card_singleton,he] at this; omega)
        have bad := hw.2.1 t
        simp [z] at bad
      · intro f hf
        apply le_antisymm _ (low f hf)
        by_contra! hlt
        have hh := Finset.sum_lt_sum low ⟨f,hf,hlt⟩
        exact (not_lt_of_ge (Finset.sum_le_sum (s := Q) (fun U _ => bound U)))
          (count.symm.trans_lt (hh.trans_eq eq))
      · intro U hu h hh
        by_contra bad
        have zero : (∑ f ∈ M, a U h f) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro f hf
          exact if_neg (fun he => bad ⟨f,hf,Finset.mem_powerset.mp (Finset.mem_filter.mp he.1).1,he.2⟩)
        exact hh.ne (zero.symm.trans (sat U hu h))
    refine ⟨fun ⟨w,hw⟩ => (audit 0 (by decide) w hw).1 rfl,?_,?_⟩
    · intro f hf
      exact ⟨⟨f,(Finset.mem_filter.mp hf).2,rf f⟩,
        fun w hw => (audit k le_rfl w hw).2.1 f hf⟩
    · intro U hu h hh
      obtain ⟨w,hw,hp⟩ := hh
      exact (audit k le_rfl w hw).2.2 U hu h hp
  have nw : ¬∃ w, W (k-1) w := (transverse (fun _ => 0)).1
  have solved : ∃ (c : Y → Y) (v : Y → F) (U : Y → Y) (h : Y → F), stable c ∧
      (∀ s, realS s → U (c s) ⊆ c s ∧ (U (c s)).card ≤ k ∧ live (U (c s)) (h (c s))) ∧
      ∀ s, realS s → (c s ∪ err s (v (c s)) ∪ J s (K (U (c s)) (h (c s)))).card ≤ b*d :=
    takeClaim X H d k (by norm_num [d]) (by norm_num [k]) (by norm_num [d,k]) hvc hw nw
  obtain ⟨c,v,U,h,hc,hu,he⟩ := solved
  let S (i : Fin n) : Y := Finset.univ.filter fun z => z.1.1 ≠ i ∧ z.2 = false
  have memS (i : Fin n) (z : X × Bool) : z ∈ S i ↔ z.1.1 ≠ i ∧ z.2 = false :=
    Finset.mem_filter.trans ⟨And.right,fun h' => ⟨Finset.mem_univ _,h'⟩⟩
  have hs (i : Fin n) : realS (S i) := by
    let g : F := fun x => decide (x.1 = i)
    refine ⟨g,Or.inr (Or.inl ⟨i, fun x => by simp [g]⟩),?_⟩
    intro z hz
    obtain ⟨hne,hz2⟩ := (memS i z).mp hz
    simp [g,hne,hz2]
  let C (i : Fin n) := (c (S i)).image (fun z => z.1.1)
  have cb (i : Fin n) : (C i).card ≤ b*d := by
    have hcc : (c (S i)).card ≤ b*d := by
      have hsub : c (S i) ⊆ c (S i) ∪ err (S i) (v (c (S i))) ∪ J (S i) (K (U (c (S i))) (h (c (S i)))) :=
        fun z hz => Finset.mem_union_left _ (Finset.mem_union_left _ hz)
      exact (Finset.card_le_card hsub).trans (he _ (hs i))
    exact Finset.card_image_le.trans hcc
  obtain ⟨i,j,hij,hj,hi⟩ := pair C cb
  have crossC (i j : Fin n) (hne : j ∉ C i) : c (S i) ⊆ S j := by
    intro z hz
    exact (memS j z).mpr ⟨fun hx => hne (Finset.mem_image.mpr ⟨z,hz,hx⟩),
      ((memS i z).mp ((hc _ (hs i)).1 hz)).2⟩
  have eq : c (S i) = c (S j) := by
    let A := S i ∩ S j
    have h1 : c A = c (S i) := (hc _ (hs i)).2 A
      (Finset.subset_inter (hc _ (hs i)).1 (crossC i j hj)) Finset.inter_subset_left
    have h2 : c A = c (S j) := (hc _ (hs j)).2 A
      (Finset.subset_inter (crossC j i hi) (hc _ (hs j)).1) Finset.inter_subset_right
    exact h1.symm.trans h2
  let V := U (c (S i))
  let g := h (c (S i))
  let L := K V g
  obtain ⟨hv,hvk,hg⟩ := hu _ (hs i)
  have neg (z : X × Bool) (hz : z ∈ V) : z.2 = false :=
    ((memS i z).mp ((hc _ (hs i)).1 (hv hz))).2
  have gap (u : Fin n) : ∃ a : Fin m, ((u,a),true) ∉ L := by
    by_contra! bad
    have tooMany (r : Fin n) (hur : u ≠ r) (ec : c (S i) = c (S r)) : False := by
      let phi (a : Fin m) : X × Bool := ((u,a),false)
      have inj : Function.Injective phi := fun a b h' => congrArg (fun z : X × Bool => z.1.2) h'
      have sub : Finset.univ.image phi ⊆ J (S r) (K (U (c (S r))) (h (c (S r)))) := by
        rw [← ec]
        intro z hz
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨(memS r _).mpr ⟨hur,rfl⟩,bad a⟩
      have hJ : (J (S r) (K (U (c (S r))) (h (c (S r))))).card ≤ b*d := by
        have hsub : J (S r) (K (U (c (S r))) (h (c (S r)))) ⊆
            c (S r) ∪ err (S r) (v (c (S r))) ∪ J (S r) (K (U (c (S r))) (h (c (S r)))) :=
          Finset.subset_union_right
        exact (Finset.card_le_card hsub).trans (he _ (hs r))
      have hh := (Finset.card_le_card sub).trans hJ
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at hh
      exact (show ¬ m ≤ b*d by unfold m d; omega) hh
    by_cases h' : u = i
    · exact tooMany j (fun h => hij (h'.symm.trans h)) eq
    · exact tooMany i h' rfl
  have chooseRep (u : Fin n) : ∃ a : Fin m,
      (∀ z ∈ V, z.1.1 = u → z.1.2 = a) ∧
        (((u,a),true) ∉ L ∨ ((u,a),false) ∈ V) := by
    by_cases h' : ∃ z ∈ V, z.1.1 = u
    · obtain ⟨z,hz,rfl⟩ := h'
      refine ⟨z.1.2,fun y hy _ => congrArg (fun t : X × Bool => t.1.2)
        (Finset.card_le_one.mp hvk _ hy _ hz),Or.inr ?_⟩
      rw [← neg z hz]
      exact hz
    · obtain ⟨a,ha⟩ := gap u
      exact ⟨a,fun z hz heq => (h' ⟨z,hz,heq⟩).elim,Or.inl ha⟩
  obtain ⟨e,he'⟩ := Classical.axiomOfChoice chooseRep
  have tr := transverse e
  dsimp only at tr
  obtain ⟨hnw,ht,hsat⟩ := tr
  have okV : V ∈ Finset.univ.filter (fun D : Y => D.card ≤ k ∧
      ∀ z ∈ D, z.1 ∈ Finset.univ.image (fun i : Fin n => (i,e i))) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvk,?_⟩
    intro z hz
    exact Finset.mem_image.mpr ⟨z.1.1,Finset.mem_univ _,
      Prod.ext rfl ((he' z.1.1).1 z hz rfl).symm⟩
  obtain ⟨f,hf,hsub,hfit⟩ := hsat V okV g hg
  have hpos : ∃ u, f (u,e u) = true := by
    rcases (Finset.mem_filter.mp hf).2 with ha | ⟨r,hr⟩ | ⟨r,hr⟩
    · exact ⟨0,ha _⟩
    · exact ⟨r,(hr _).mpr rfl⟩
    · exact ⟨r,(hr _).mpr (Or.inl rfl)⟩
  obtain ⟨u,hpos⟩ := hpos
  have mem : ((u,e u),true) ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,⟨ht f hf,hsub,hfit⟩,?_⟩
    exact Finset.mem_image.mpr ⟨(u,e u), Finset.mem_image.mpr
      ⟨u,Finset.mem_univ _,rfl⟩,Prod.ext rfl hpos⟩
  have bad := hfit _ (hsub ((he' u).2.resolve_left (not_not.mpr mem)))
  have good : g (u,e u) = true := hfit ((u,e u),true) (Finset.mem_image.mpr ⟨(u,e u),Finset.mem_image.mpr
      ⟨u,Finset.mem_univ _,rfl⟩,Prod.ext rfl hpos⟩)
  exact Bool.false_ne_true (bad.symm.trans good)
