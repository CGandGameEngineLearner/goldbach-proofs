import Conjectures.TriangleLogSaving.Dn01.Small

def loFind (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, _, _, _ => decide (k=0)
  | _+1, 0, _, _, _ => true
  | r+1, k+1, b, c, d =>
    (((b ||| c) &&& d ||| (b &&& c)) == 0 &&
    loFind n r k ((b ||| 1) <<< 1) ((c ||| 2^n) >>> 1) (d ||| b ||| c)) ||
      loFind n r (k+1) (b <<< 1) (c >>> 1) d
termination_by structural r _ _ _ _ => r

lemma loScan (n : ℕ) [NeZero n] (S : Finset ℕ)
    (hs : ∀ y ∈ S, y < n)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ S, ∀ b ∈ S,
      x ≠ y → (x:ZMod n)-y = (a:ZMod n)-b → x = a ∧ y = b)
    (r k x b c d : ℕ) (hr : x+r=n) (hk : (S.filter fun y => x ≤ y).card=k)
    (hb : ∀ j, b.testBit j = true → ∃ y ∈ S, y < x ∧ (j : ZMod n) = x - (y:ZMod n))
    (hc : ∀ j, c.testBit j = true → ∃ y ∈ S, y < x ∧ (j : ZMod n) = y - (x:ZMod n))
    (hm : ∀ j, d.testBit j = true → ∃ y ∈ S, ∃ z ∈ S, y < x ∧ z < x ∧
      (j : ZMod n) = y - (z:ZMod n)) :
    loFind n r k b c d = true := by
  induction r generalizing k x b c d with
  | zero =>
    have h : (S.filter fun y => x ≤ y) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hm',hle⟩ := Finset.mem_filter.mp hy
      have := hs y hm'
      omega
    rw [h,Finset.card_empty] at hk
    simp [loFind,hk.symm]
  | succ r ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [loFind,Bool.or_eq_true]
      have bstep (m : ℕ)
          (hp : ∀ j, m.testBit j = true → ∃ y ∈ S, y ≤ x ∧ (j:ZMod n) = x - (y:ZMod n)) :
          ∀ j, (m <<< 1).testBit j = true → ∃ y ∈ S, y < x+1 ∧ (j:ZMod n) = (↑(x+1) : ZMod n) - y := by
        intro j hj
        simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hj
        obtain ⟨y,hy,h,e⟩ := hp _ hj.2
        refine ⟨y,hy,by omega,?_⟩
        rw [Nat.cast_sub hj.1,Nat.cast_one] at e
        push_cast
        linear_combination e
      have cstep (m : ℕ)
          (hp : ∀ j, m.testBit j = true → ∃ y ∈ S, y ≤ x ∧ (j:ZMod n) = y - (x:ZMod n)) :
          ∀ j, (m >>> 1).testBit j = true → ∃ y ∈ S, y < x+1 ∧ (j:ZMod n) = y - (↑(x+1) : ZMod n) := by
        intro j hj
        rw [Nat.testBit_shiftRight] at hj
        obtain ⟨y,hy,h,e⟩ := hp _ hj
        refine ⟨y,hy,by omega,?_⟩
        push_cast at e ⊢
        linear_combination e
      have mstep (j) (hj : d.testBit j = true) :
          ∃ y ∈ S, ∃ z ∈ S, y < x+1 ∧ z < x+1 ∧ (j:ZMod n) = y - (z:ZMod n) := by
        obtain ⟨y,hy,z,hz,h,h',e⟩ := hm _ hj
        exact ⟨y,hy,z,hz,by omega,by omega,e⟩
      by_cases h : x ∈ S
      · left
        rw [Bool.and_eq_true,beq_iff_eq]
        constructor
        · apply Nat.eq_of_testBit_eq
          intro i
          simp only [Nat.testBit_or,Nat.testBit_and,Nat.zero_testBit]
          by_contra he
          have hc' : ((b.testBit i = true ∨ c.testBit i = true) ∧ d.testBit i = true) ∨
              b.testBit i = true ∧ c.testBit i = true := by
            simp only [← Bool.or_eq_true,← Bool.and_eq_true]
            exact Bool.eq_true_of_not_eq_false he
          rcases hc' with ⟨hi,hi'⟩|⟨hi,hi'⟩
          · obtain ⟨a,ha,z,hz,h₁,h₂,e⟩ := hm _ hi'
            rcases hi with hi|hi
            · obtain ⟨y,hy,hy',e'⟩ := hb _ hi
              have := hd x h y hy a ha z hz (by omega) (e'.symm.trans e)
              omega
            · obtain ⟨y,hy,hy',e'⟩ := hc _ hi
              have := hd y hy x h a ha z hz (by omega) (e'.symm.trans e)
              omega
          · obtain ⟨y,hy,hy',e⟩ := hb _ hi
            obtain ⟨z,hz,hz',e'⟩ := hc _ hi'
            have := hd x h y hy z hz x h (by omega) (e.symm.trans e')
            omega
        apply ih _ (x+1) _ _ _ (by omega)
        · have eq : (S.filter fun y => x ≤ y) = insert x (S.filter fun y => x+1 ≤ y) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert]
            by_cases hx : y = x
            · subst y; simp [h]
            · simp [hx,show x ≤ y ↔ x+1 ≤ y by omega]
          rw [eq,Finset.card_insert_of_notMem (by simp)] at hk
          omega
        · apply bstep
          intro j hj
          rw [Nat.testBit_or,Bool.or_eq_true] at hj
          rcases hj with hj|hj
          · obtain ⟨y,hy,hy',e⟩ := hb _ hj
            exact ⟨y,hy,hy'.le,e⟩
          · have he : j = 0 := by
              rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at hj
              exact hj.symm
            exact ⟨x,h,le_rfl,by simp [he]⟩
        · apply cstep
          intro j hj
          rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hj
          rcases hj with hj|hj
          · obtain ⟨y,hy,hy',e⟩ := hc _ hj
            exact ⟨y,hy,hy'.le,e⟩
          · exact ⟨x,h,le_rfl,by rw [← hj,ZMod.natCast_self,sub_self]⟩
        · intro j hj
          simp only [Nat.testBit_or,Bool.or_eq_true] at hj
          rcases hj with (hj|hj)|hj
          · exact mstep _ hj
          · obtain ⟨y,hy,hy',e⟩ := hb _ hj
            exact ⟨x,h,y,hy,by omega,by omega,e⟩
          · obtain ⟨y,hy,hy',e⟩ := hc _ hj
            exact ⟨y,hy,x,h,by omega,by omega,e⟩
      · right
        apply ih _ (x+1) _ _ _ (by omega) _ _ _ mstep
        · have eq : (S.filter fun y => x+1 ≤ y) = (S.filter fun y => x ≤ y) := by
            ext y
            simp only [Finset.mem_filter]
            by_cases hx : y = x
            · simp [hx,h]
            · rw [show x+1 ≤ y ↔ x ≤ y by omega]
          rwa [eq]
        · apply bstep
          intro j hj
          obtain ⟨y,hy,hy',e⟩ := hb _ hj
          exact ⟨y,hy,hy'.le,e⟩
        · apply cstep
          intro j hj
          obtain ⟨y,hy,hy',e⟩ := hc _ hj
          exact ⟨y,hy,hy'.le,e⟩

lemma loN (n : ℕ) [NeZero n] (hn : n=43 ∨ n=45)
    (S : Finset ℕ) (hs : ∀ y ∈ S, y < n)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ S, ∀ b ∈ S,
      x ≠ y → (x:ZMod n)-y = (a:ZMod n)-b → x = a ∧ y = b)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (h7 : S.card=7) :
    loFind n (n-2) 5 (2^1 ||| 2^2) (2^(n-2) ||| 2^(n-1)) (2^1 ||| 2^(n-1)) = true := by
  apply loScan n S hs hd _ _ 2 _ _ _ (by omega)
  · have e : S.filter (fun y => 2 ≤ y) = (S.erase 0).erase 1 := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_erase]
      grind
    rw [e, Finset.card_erase_of_mem (by simp [h1]),Finset.card_erase_of_mem h0,h7]
  · intro j hj
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with rfl|rfl
    · exact ⟨1,h1,by decide,by norm_num⟩
    · exact ⟨0,h0,by decide,by norm_num⟩
  · intro j hj
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with rfl|rfl
    · exact ⟨0,h0,by decide,by rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_zero]⟩
    · exact ⟨1,h1,by decide,by rw [Nat.cast_sub (by omega),ZMod.natCast_self];norm_num⟩
  · intro j hj
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
    rcases hj with rfl|rfl
    · exact ⟨1,h1,0,h0,by decide,by decide,by simp⟩
    · exact ⟨0,h0,1,h1,by decide,by decide,by rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_zero]⟩

def loD {n : ℕ} (B : Finset (ZMod n)) (z : ZMod n) :=
  (B.filter fun x => x+z ∈ B).card

lemma loNormalize (n : ℕ) [NeZero n] (hn : n=43 ∨ n=45)
    (B : Finset (ZMod n)) (h7 : B.card = 7)
    (hd : ∀ z : ZMod n, z ≠ 0 → loD B z ≤ 1)
    (z : ZMod n) (hz : Function.Injective (fun x => z*x)) (hp : 0 < loD B z) :
    loFind n (n-2) 5 (2^1 ||| 2^2) (2^(n-2) ||| 2^(n-1)) (2^1 ||| 2^(n-1)) = true := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
  obtain ⟨ha,haz⟩ := Finset.mem_filter.mp ha
  let f := fun x : ℕ => a + z*(x:ZMod n)
  let S := (Finset.range n).filter fun x => f x ∈ B
  have hS (x) (hx : x ∈ S) := Finset.mem_filter.mp hx
  have hl (x) (hx : x ∈ S) := Finset.mem_range.mp (hS x hx).1
  have hi : Set.InjOn f S := by
    intro x hx y hy e
    have q : (x:ZMod n) = y := hz (add_left_cancel e)
    simpa [ZMod.val_natCast_of_lt (hl x hx),ZMod.val_natCast_of_lt (hl y hy)] using congrArg ZMod.val q
  have he : S.image f = B := by
    ext b
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (hS x hx).2
    · intro h
      obtain ⟨t,ht⟩ := Finite.surjective_of_injective hz (b-a)
      have e : f t.val = b := by
        change z*t = b-a at ht
        simp [f,ht]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr t.val_lt, by rwa [e]⟩, e⟩
  refine loN n hn S hl ?_ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [f] using ha⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [f] using haz⟩)
    (by rw [← Finset.card_image_of_injOn hi,he,h7])
  intro x hx y hy u hu v hv hxy e
  have e' : f x - f y = f u - f v := by
    unfold f
    linear_combination z * e
  have dn : f x-f y ≠ 0 := sub_ne_zero.mpr fun eq => hxy (hi hx hy eq)
  have yv : y = v := by
    apply hi hy hv
    apply Finset.card_le_one.mp (hd _ dn)
    · exact Finset.mem_filter.mpr ⟨(hS _ hy).2,by simpa using (hS _ hx).2⟩
    · exact Finset.mem_filter.mpr ⟨(hS _ hv).2,by rw [e'];simpa using (hS _ hu).2⟩
  subst v
  exact ⟨hi hx hu (by linear_combination e'),rfl⟩

lemma loTotal {n : ℕ} [NeZero n] (B : Finset (ZMod n)) :
    (∑ z ∈ Finset.univ.erase 0, loD B z) + B.card = B.card * B.card := by
  have h : loD B 0 = B.card := by simp [loD]
  rw [← h, Finset.sum_erase_add _ _ (Finset.mem_univ _),h]
  simp only [loD,Finset.card_filter]
  rw [Finset.sum_comm]
  have hs (a : ZMod n) : (∑ z : ZMod n, if a + z ∈ B then 1 else 0 : ℕ) = B.card := by
    calc
      _ = ∑ x : ZMod n, (if x ∈ B then 1 else 0 : ℕ) :=
        Equiv.sum_comp (Equiv.addLeft a) (fun z => if z ∈ B then 1 else 0 : ZMod n → ℕ)
      _ = _ := by simp
  simp [hs]

lemma loNorm2 (n : ℕ) [NeZero n] (hn : n=43 ∨ n=45)
    (B H : Finset (ZMod n)) (h7 : B.card = 7) (hh : H.card+43=n)
    (hd : ∀ z : ZMod n, 1 ≤ loD B z + loD H z) :
    loFind n (n-2) 5 (2^1 ||| 2^2) (2^(n-2) ||| 2^(n-1)) (2^1 ||| 2^(n-1)) = true := by
  have he : ∀ z : ZMod n, z ≠ 0 → 1 = loD B z + loD H z := by
    have ht := loTotal B
    have ht' := loTotal H
    have hc : (∑ _z ∈ (Finset.univ : Finset (ZMod n)).erase 0, (1:ℕ)) =
        ∑ z ∈ Finset.univ.erase 0, (loD B z + loD H z) := by
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card,
        smul_eq_mul,mul_one,Finset.sum_add_distrib]
      rw [h7] at ht
      rcases hn with h|h
      · rw [show H.card=0 by omega] at ht'
        omega
      · rw [show H.card=2 by omega] at ht'
        omega
    intro z hz
    exact (Finset.sum_eq_sum_iff_of_le (fun a _ => hd a)).mp hc z (by simp [hz])
  have hd' (z : ZMod n) (hz : z ≠ 0) : loD B z ≤ 1 := by have := he z hz; omega
  by_cases h : 0 < loD B 1
  · exact loNormalize n hn B h7 hd' 1 (by intro x y h;simpa using h) h
  apply loNormalize n hn B h7 hd' 2
  · have h2 : (2 : ZMod n) * ((↑((n+1)/2 : ℕ)) : ZMod n) = 1 := by
      rcases hn with rfl|rfl <;> decide
    intro x y hxy
    change (2:ZMod n)*x = 2*y at hxy
    calc
      x = 2 * ((↑((n+1)/2 : ℕ)) : ZMod n) * x := by rw [h2,one_mul]
      _ = 2 * ((↑((n+1)/2 : ℕ)) : ZMod n) * y := by
        linear_combination ((↑((n+1)/2 : ℕ)) : ZMod n) * hxy
      _ = y := by rw [h2,one_mul]
  · by_contra h'
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < loD H 1 by have := hd 1;omega)
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < loD H 2 by have := hd 2;omega)
    obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    have h1 : (1:ZMod n) ≠ 0 := by rcases hn with rfl|rfl <;> decide
    have h2 : (2:ZMod n) ≠ 0 := by rcases hn with rfl|rfl <;> decide
    have h3 : (3:ZMod n) ≠ 0 := by rcases hn with rfl|rfl <;> decide
    have hs : H = {a,a+1} := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx;rcases hx with rfl|rfl <;> assumption
      · have hne : a ≠ a+1 := by simpa using h1
        rw [Finset.card_insert_of_notMem (by simp [hne]),Finset.card_singleton]
        omega
    rw [hs] at hb hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hb'
    rcases hb with rfl|rfl
    · apply h2
      rcases hb' with e|e
      · linear_combination e
      · exfalso
        apply h1
        linear_combination e
    · rcases hb' with e|e
      · apply h3;linear_combination e
      · apply h2;linear_combination e

lemma loVal {n : ℕ} [NeZero n] (f : ℕ → ℕ) :
    (∑ x : ZMod n, f x.val) = ∑ i ∈ Finset.range n, f i := by
  apply Finset.sum_bij (fun x _ => x.val)
  · exact fun x _ => Finset.mem_range.mpr x.val_lt
  · exact fun _ _ _ _ h => ZMod.val_injective n h
  · exact fun i hi => ⟨i,Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
  · exact fun _ _ => rfl

lemma loBX {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (z : ZMod n) :
    (loD B z : ZMod 2) = ∑ x : ZMod n, (if x ∈ B then 1 else 0 : ZMod 2) *
      (if x+z ∈ B then 1 else 0) := by
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,mul_one]
  rfl

lemma loResult (n : ℕ) (hn : n = 43 ∨ n = 45) (v w : ℕ → ℕ)
    (h0 : v 0 = 7) (h1 : ∀ x ∈ Finset.range n, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range n, w x ≤ 2)
    (hw : ((Finset.range n).filter fun x => w x = 1).card = 7)
    (hv : ((Finset.range n).filter fun x => v x = 0).card + 43 = n)
    (hc : ∀ h ∈ Finset.range n, (∑ x ∈ Finset.range n, v x * v ((x+h) % n)) =
        ∑ x ∈ Finset.range n, w x * w ((x+h) % n)) :
    loFind n (n-2) 5 (2^1 ||| 2^2) (2^(n-2) ||| 2^(n-1)) (2^1 ||| 2^(n-1)) = true := by
  have : NeZero n := ⟨by omega⟩
  let B := Finset.univ.filter fun x : ZMod n => w x.val = 1
  let H := Finset.univ.filter fun x : ZMod n => v x.val = 0
  have hB : B.card = 7 := by
    rw [← hw,Finset.card_filter,Finset.card_filter]
    exact loVal (fun i => if w i = 1 then 1 else 0)
  have hH : H.card +43=n := by
    rw [Finset.card_filter] at hv
    rw [Finset.card_filter,loVal (fun i => if v i = 0 then 1 else 0)]
    exact hv
  let j := fun x : ZMod n => if x ∈ H then (1:ZMod 2) else 0
  have hBW (x : ZMod n) : (w x.val : ZMod 2) = if x ∈ B then 1 else 0 := by
    have ha := h2 x.val (Finset.mem_range.mpr x.val_lt)
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]
    generalize w x.val = t at *
    interval_cases t <;> norm_num; decide
  have hHV (x : ZMod n) : (v x.val : ZMod 2) = 1+j x := by
    simp only [j,H,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hz : x.val = 0
    · rw [hz,h0];decide
    have ha := h1 x.val (Finset.mem_range.mpr x.val_lt) hz
    generalize v x.val = t at *
    interval_cases t <;> norm_num; decide
  apply loNorm2 n hn B H hB hH
  intro z
  have he := hc z.val (Finset.mem_range.mpr z.val_lt)
  rw [← loVal (n:=n), ← loVal (n:=n)] at he
  have hp := congrArg (fun m : ℕ => (m:ZMod 2)) he
  simp only [Nat.cast_sum, Nat.cast_mul, ← ZMod.val_add, hBW,hHV, ← loBX B z] at hp
  have hh : (loD H z: ZMod 2) = ∑ x : ZMod n, j x * j (x+z) := loBX H z
  have hu : (∑ x : ZMod n, j (x+z)) = ∑ x : ZMod n, j x :=
    Equiv.sum_comp (Equiv.addRight z) j
  simp only [add_mul,mul_add,one_mul,mul_one,Finset.sum_add_distrib,← hh,hu] at hp
  have hn' : (∑ _ : ZMod n, (1:ZMod 2)) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    rcases hn with rfl|rfl <;> decide
  rw [hn'] at hp
  by_contra h
  rw [show loD H z=0 by omega,show loD B z=0 by omega] at hp
  generalize (∑ x : ZMod n, j x) = t at hp
  revert hp
  fin_cases t <;> simp <;> decide


set_option maxHeartbeats 5000000 in
lemma check4345 : loFind 43 41 5 6 (2^41 ||| 2^42) (2^1 ||| 2^42) = false ∧
    loFind 45 43 5 6 (2^43 ||| 2^44) (2^1 ||| 2^44) = false := by
  constructor <;> decide +kernel

lemma lo4345 : (open scoped Classical in
let good := fun n : ℕ =>
  let I := Finset.range n
  let C := fun (u : ℕ → ℕ) (h : ℕ) => ∑ x ∈ I, u x * u ((x+h) % n)
  0 < n ∧ ∃ v w : ℕ → ℕ, (∑ x ∈ I, v x) = 49 ∧ (∑ x ∈ I, w x) = 49 ∧
    v 0 = 7 ∧ (∀ x ∈ I, x ≠ 0 → v x ≤ 1) ∧ (∀ x ∈ I, w x ≤ 2) ∧
    ∀ h ∈ I, C v h = C w h
¬ good 43 ∧ ¬ good 45) := by
  intro good
  have hh (n) (h : n = 43 ∨ n = 45) : ¬ good n := by
    intro hg
    obtain ⟨hn,v,w,hv,hw,h0,h1,h2,hc⟩ := hg
    obtain ⟨ha,hb⟩ := count161 n v w hn hv hw h0 h1 h2 (hc 0 (Finset.mem_range.mpr hn))
    have he := loResult n h v w h0 h1 h2 ha hb hc
    have no : loFind n (n-2) 5 (2^1 ||| 2^2) (2^(n-2) ||| 2^(n-1)) (2^1 ||| 2^(n-1)) = false := by
      rcases h with rfl|rfl
      · exact check4345.1
      · exact check4345.2
    rw [no] at he
    contradiction
  exact ⟨hh 43 (Or.inl rfl), hh 45 (Or.inr rfl)⟩
