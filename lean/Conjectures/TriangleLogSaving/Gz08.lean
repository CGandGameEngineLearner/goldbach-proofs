import Mathlib
import Conjectures.TriangleLogSaving.Gc07

namespace NightShift

def rough (n : ℕ) (U : Finset ℕ) := ∀ x ∈ U, 2*x < n ∧
  Real.sqrt (Real.log n) < Real.log (n-x).minFac

def sees (U : Finset ℕ) (x : ℕ) (a : ℤ) := ∃ y ∈ U, (x:ℤ)+a = y

def eligible (n : ℕ) (X : Finset ℕ) := ∀ x ∈ X, n ≤ 4*x ∧ 2*x < n ∧ x.Prime

def sieve (n l : ℕ) (δ : ℝ) :=
  ∀ U X : Finset ℕ, rough n U → eligible n X →
    ∀ H : Finset ℤ, H.card = l → (∀ x ∈ X, ∀ a ∈ H, sees U x a) →
      (X.card:ℝ)*(Real.log n)^((1:ℝ)+(l:ℝ)/2-δ) ≤ n

theorem getSieve (δ : ℝ) (hδ : 0 < δ) (l : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, sieve n l δ := by
  filter_upwards [DualSieve319.uniform 1 l (by decide) δ hδ] with n hn
  intro U X hu hx H hh hs
  rcases X.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · simp
  let f := fun a : ℤ => a - (n:ℤ)
  have hz (a) (ha : a ∈ H) : -(2*(n:ℤ)) ≤ f a ∧ f a < 0 := by
    obtain ⟨w,hw,e⟩ := hs y hy a ha
    have := (hu w hw).1
    have := (hx y hy).2.1
    unfold f
    omega
  have h0 : (0:ℤ) ∉ H.image f := by
    intro h
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
    exact (hz _ ha).2.ne e
  have ha : (insert (0:ℤ) (H.image f)).card = 1+l := by
    rw [Finset.card_insert_of_notMem h0,Finset.card_image_of_injective _ (show Function.Injective f by
      intro a b e; unfold f at e; omega),hh,Nat.add_comm]
  have h1 (x) (h : x ∈ X) : DualSieve319.strong n ((x:ℤ)+0) := by
    simp [DualSieve319.strong,(hx _ h).2.2,(hx _ h).1]
  have hb (a) (ha : a ∈ insert (0:ℤ) (H.image f)) : |a| ≤ 2*(n:ℤ) := by
    rcases Finset.mem_insert.mp ha with rfl|h
    · simp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    exact abs_le.mpr ⟨(hz _ hb).1,by have := (hz _ hb).2; omega⟩
  have hr := hn _ {0} (by simp) ha (by simp) hb X (by
    intro x h
    refine ⟨by have := (hx _ h).2.1; omega,?_,by simpa using h1 x h⟩
    intro a m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Or.inl (h1 _ h)
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨w,hw,e⟩ := hs x h b hb
    right
    unfold DualSieve319.weak
    have hv := (hu w hw).1
    rw [show ((x:ℤ)+f b).natAbs = n-w by unfold f; omega]
    exact (hu w hw).2)
  simpa using hr

theorem cover_sign (P W : Finset ℕ) (C D : Finset ℤ) (f g : ℤ → ℤ)
    (eq : ∀ z : ℤ,
      (∑ t ∈ C, ∑ p ∈ P, if t + (p:ℤ) = z then f t else 0) =
      (∑ u ∈ D, ∑ w ∈ W, if u + (w:ℤ) = z then g u else 0))
    (t : ℤ) (ht : t ∈ C) (hp : 0 < f t) (x : ℕ) (hx : x ∈ P) :
    (∃ u ∈ D, sees W x (t-u)) ∨ (∃ j ∈ C, f j < 0 ∧ sees P x (t-j)) := by
  by_contra! h
  have a : (∑ u ∈ D, ∑ w ∈ W, if u + (w:ℤ) = t+x then g u else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro w hw
    exact ite_eq_right (fun e => (h.1 u hu ⟨w,hw,by omega⟩).elim)
  rw [← eq] at a
  have b : 0 < (∑ j ∈ C, ∑ y ∈ P, if j + (y:ℤ) = t+x then f j else 0) := by
    apply Finset.sum_pos'
    · intro j hj
      apply Finset.sum_nonneg
      intro y hy
      split
      · rename_i he
        exact le_of_not_gt fun hn => h.2 j hj hn ⟨y,hy,by omega⟩
      exact le_rfl
    refine ⟨t,ht,Finset.sum_pos' (fun i _ => by split <;> omega) ⟨x,hx,?_⟩⟩
    simpa
  exact b.ne' a

theorem union_bound (X : Finset ℕ) (D : Finset ℤ) (F : ℤ → Finset ℕ)
    (n : ℕ) (L a b : ℝ) (hL : 0 < L)
    (hD : (D.card:ℝ) ≤ L^b)
    (h : ∀ u ∈ D, ((F u).card:ℝ)*L^(a+b) ≤ n) :
    ((D.biUnion F).card:ℝ)*L^a ≤ n := by
  have h1 : ((D.biUnion F).card:ℝ) ≤ ∑ u ∈ D, ((F u).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := D) (t := F))
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hL b)
  rw [mul_assoc,← Real.rpow_add hL]
  calc
    _ ≤ (∑ u ∈ D, ((F u).card:ℝ))*L^(a+b) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ∑ _u ∈ D, (n:ℝ) := by rw [Finset.sum_mul]; exact Finset.sum_le_sum h
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hD (by positivity)

theorem estimate {n : ℕ} {δ : ℝ} {s : ℤ} {X U : Finset ℕ}
    (hδ : δ ≤ 1/4) (h3 : sieve n 3 δ) (h4 : sieve n 4 δ)
    (hu : rough n U) (hx : eligible n X)
    (hs : s ≠ 0) (h0 : ∀ x ∈ X, sees U x 0 ∧ sees U x s)
    (D C : Finset ℤ) (t : ℤ) (hL : 1 ≤ Real.log n)
    (hd : (D.card:ℝ) ≤ Real.log n^((1:ℝ)/2-2*δ))
    (hc : (C.card:ℝ) ≤ Real.log n^((1:ℝ)-2*δ))
    (cover : ∀ x ∈ X, (∃ u ∈ D, t-u ≠ 0 ∧ t-u ≠ s ∧ sees U x (t-u)) ∨
        ∃ j ∈ C, t-j ≠ 0 ∧ t-j ≠ s ∧ sees U x (t-j) ∧ sees U x (t-j+s)) :
    (X.card:ℝ)*Real.log n^((2:ℝ)+δ) ≤ 3*n := by
  classical
  let L := Real.log n
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let F := fun u => X.filter fun x => t-u ≠ 0 ∧ t-u ≠ s ∧ sees U x (t-u)
  let G := fun j => (F j).filter fun x => t-j+s ≠ 0 ∧ sees U x (t-j+s)
  have sub : X ⊆ (D.biUnion F ∪ C.biUnion G) ∪ F (t+s) := by
    intro x hx
    rcases cover x hx with ⟨u,hi,h⟩|⟨j,hj,ha,hb,hc,hd⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u,hi,Finset.mem_filter.mpr ⟨hx,h⟩⟩))
    have m : x ∈ F j := Finset.mem_filter.mpr ⟨hx,ha,hb,hc⟩
    by_cases he : t-j+s = 0
    · exact Finset.mem_union_right _ ((show j=t+s by omega) ▸ m)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨m,he,hd⟩⟩))
  have f (u : ℤ) : ((F u).card:ℝ)*L^((2:ℝ)+δ+(1/2-2*δ)) ≤ n := by
    rcases (F u).eq_empty_or_nonempty with e|⟨y,hy⟩
    · simp [e]
    obtain ⟨_,ha,hb,_⟩ := Finset.mem_filter.mp hy
    have hn := h3 U (F u) hu (fun x h => hx x (Finset.mem_filter.mp h).1)
      {t-u,s,0} (by simp [ha,hb,hs]) (by
        intro x h a m
        obtain ⟨hi,_,_,hr⟩ := Finset.mem_filter.mp h
        simp only [Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl|rfl|rfl
        · exact hr
        · exact (h0 x hi).2
        exact (h0 x hi).1)
    rw [show (2:ℝ)+δ+(1/2-2*δ) = 1+((3:ℕ):ℝ)/2-δ by push_cast; ring]
    exact hn
  have g (j : ℤ) : ((G j).card:ℝ)*L^((2:ℝ)+δ+(1-2*δ)) ≤ n := by
    rcases (G j).eq_empty_or_nonempty with e|⟨y,hy⟩
    · simp [e]
    obtain ⟨m,hc,_⟩ := Finset.mem_filter.mp hy
    obtain ⟨_,ha,hb,_⟩ := Finset.mem_filter.mp m
    have hn := h4 U (G j) hu (fun x h => hx x (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)
      {t-j+s,t-j,s,0} (by simp [ha,hb,hs,hc,show t-j+s ≠ t-j by omega,show t-j+s ≠ s by omega]) (by
        intro x h a m
        obtain ⟨hh,_,hr⟩ := Finset.mem_filter.mp h
        obtain ⟨hi,_,_,hr'⟩ := Finset.mem_filter.mp hh
        simp only [Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl|rfl|rfl|rfl
        · exact hr
        · exact hr'
        · exact (h0 x hi).2
        exact (h0 x hi).1)
    rw [show (2:ℝ)+δ+(1-2*δ) = 1+((4:ℕ):ℝ)/2-δ by push_cast; ring]
    exact hn
  have e (hδ : δ ≤ 1/4) : ((F (t+s)).card:ℝ)*L^((2:ℝ)+δ) ≤ n := by
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL
      (show (2:ℝ)+δ ≤ 2+δ+(1/2-2*δ) by linarith)) (by positivity)).trans (f _)
  have a := union_bound X D F n L (2+δ) (1/2-2*δ) hl hd (fun i _ => f i)
  have b := union_bound X C G n L (2+δ) (1-2*δ) hl hc (fun i _ => g i)
  have le : (X.card:ℝ) ≤ (D.biUnion F).card + ((C.biUnion G).card:ℝ) + (F (t+s)).card := by
    exact_mod_cast (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  apply (mul_le_mul_of_nonneg_right le (show 0 ≤ L^((2:ℝ)+δ) by positivity)).trans
  linarith [e hδ]

theorem large {n : ℕ} {δ c : ℝ} (hn : 0 < n) (hL : 1 ≤ Real.log n) (hc : 0 < c)
    (hw : 3/c < Real.log n^δ) (x : ℝ)
    (hx : c * ((n:ℝ)^2 / ((Real.log n)^2 * (Nat.totient n:ℝ))) ≤ x) :
    3*(n:ℝ) < x * Real.log n ^ ((2:ℝ)+δ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hφ : (0:ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr hn
  have hl : 0 < Real.log n := by linarith
  have ht : (Nat.totient n:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have e : c * n ≤ x * Real.log n ^ 2 := by
    apply le_of_mul_le_mul_right _ hφ
    rw [mul_assoc x]
    apply le_trans _ ((div_le_iff₀ (by positivity : 0 < (Real.log n)^2 * (Nat.totient n:ℝ))).mp
      (by rw [mul_div_assoc]; exact hx : c * (n:ℝ)^2 / ((Real.log n)^2 * (Nat.totient n:ℝ)) ≤ x))
    rw [mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp.le) hc.le
  rw [Real.rpow_add hl,Real.rpow_two,← mul_assoc]
  exact lt_of_lt_of_le (by nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hw) hp])
    (mul_le_mul_of_nonneg_right e (by positivity))

theorem negative {n : ℕ} {δ : ℝ} (hδ : δ ≤ 1/4) (h3 : sieve n 3 δ) (h4 : sieve n 4 δ)
    (hL : 1 ≤ Real.log n) (P Q W U X : Finset ℕ) (hu : rough n U) (hx : eligible n X)
    (hp : X ⊆ P) (sub : P ∪ Q ∪ W ⊆ U) (dp : Disjoint P Q) (dw : Disjoint (P ∪ Q) W)
    (s : ℤ) (hs : s ≠ 0) (tr : ∀ x ∈ P, sees Q x s)
    (big : 3*(n:ℝ) < (X.card:ℝ)*Real.log n^((2:ℝ)+δ))
    (C D : Finset ℤ) (f g : ℤ → ℤ)
    (eq : ∀ z : ℤ,
      (∑ t ∈ C, ∑ p ∈ P, if t + (p:ℤ) = z then f t else 0) =
      (∑ u ∈ D, ∑ w ∈ W, if u + (w:ℤ) = z then g u else 0))
    (hd : (D.card:ℝ) ≤ Real.log n^((1:ℝ)/2-2*δ))
    (t : ℤ) (ht : t ∈ C) (pos : 0 < f t) :
    Real.log n ^ ((1:ℝ)-2*δ) ≤ ((C.filter fun j => f j < 0).card:ℝ) := by
  by_contra! h
  have hP (x) (m : x ∈ P) : x ∈ U := sub (Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have hQ (x) (m : x ∈ Q) : x ∈ U := sub (Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have h0 (x) (m : x ∈ X) : sees U x 0 ∧ sees U x s := by
    obtain ⟨y,hy,e⟩ := tr x (hp m)
    exact ⟨⟨x,hP _ (hp m),by simp⟩,y,hQ _ hy,e⟩
  apply big.not_ge
  refine estimate hδ h3 h4 hu hx hs h0 D _ t hL hd h.le ?_
  intro x mx
  obtain ⟨y,hy,e⟩ := tr x (hp mx)
  rcases cover_sign P W C D f g eq t ht pos x (hp mx) with ⟨u,mu,w,mw,ew⟩|⟨j,mj,hj,p,mp,ep⟩
  · have nw := Finset.disjoint_right.mp dw mw
    have a : w ≠ x := by rintro rfl; exact nw (Finset.mem_union_left _ (hp mx))
    have b : w ≠ y := by rintro rfl; exact nw (Finset.mem_union_right _ hy)
    exact Or.inl ⟨u,mu,by omega,by omega,w,sub (Finset.mem_union_right _ mw),ew⟩
  have a : t ≠ j := by rintro rfl; omega
  have b : p ≠ y := by rintro rfl; exact Finset.disjoint_left.mp dp mp hy
  obtain ⟨z,mz,ez⟩ := tr p mp
  exact Or.inr ⟨j,Finset.mem_filter.mpr ⟨mj,hj⟩,by omega,by omega,⟨p,hP _ mp,ep⟩,
    z,hQ _ mz,by omega⟩

end NightShift


theorem Conjectures.TriangleLogSaving.Gz08 : (open scoped Classical in
∀ c ε : ℝ, 0 < c → 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Y := (n:ℝ)^2 / (L^2 * (Nat.totient n : ℝ))
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
let trans := fun (X Y : Finset ℕ) (s : ℤ) =>
    ∀ z : ℤ, (∃ x ∈ X, z = (x:ℤ)+s) ↔ (∃ y ∈ Y, z = (y:ℤ))
let cert := fun (P W : Finset ℕ) (C D : Finset ℤ) (f g : ℤ → ℤ) =>
  C.Nonempty ∧ D.Nonempty ∧ (∀ t ∈ C, f t ≠ 0) ∧ (∀ u ∈ D, g u ≠ 0) ∧
  ∀ z : ℤ,
    (∑ t ∈ C, ∑ p ∈ P, if t + (p:ℤ) = z then f t else 0) =
    (∑ u ∈ D, ∑ w ∈ W, if u + (w:ℤ) = z then g u else 0)
∀ P Q W : Finset ℕ, P ∪ Q ∪ W ⊆ U → Disjoint P Q →
 Disjoint (P ∪ Q) W → W.Nonempty → (∃ s : ℤ, s ≠ 0 ∧ trans P Q s) →
 c*Y ≤ ((P ∩ A).card:ℝ) →
 ∀ (C D : Finset ℤ) (f g : ℤ → ℤ), cert P W C D f g →
 L^((1:ℝ)/2-ε) ≤ (D.card:ℝ) ∨
 (L^((1:ℝ)-ε) ≤ ((C.filter fun t => f t < 0).card:ℝ) ∧
  L^((1:ℝ)-ε) ≤ ((C.filter fun t => 0 < f t).card:ℝ))) := by
  classical
  intro c ε hc he
  let δ := min (ε/2) (1/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hde : 2*δ ≤ ε := by have := min_le_left (ε/2) (1/4:ℝ); unfold δ; linarith
  have h4 : δ ≤ 1/4 := min_le_right _ _
  have hl : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Filter.eventually_atTop.mp
  filter_upwards [NightShift.getSieve δ hd 3,NightShift.getSieve δ hd 4,
    hl.eventually (Filter.eventually_ge_atTop 1),
    ((tendsto_rpow_atTop hd).comp hl).eventually (Filter.eventually_gt_atTop (3/c))] with
    n h3 h4' hl' hb
  intro hn _ L Y I A U trans cert P Q W sub dp dw _ ⟨s,hs,tr⟩ big C D f g hcert
  have hL : 1 ≤ L := hl'
  have hL0 : 0 < L := by linarith
  have hu : NightShift.rough n U := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_filter.mp a).2.2,b⟩
  have hx : NightShift.eligible n (P ∩ A) := by
    intro x m
    obtain ⟨a,b⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp m).2
    exact ⟨(Finset.mem_filter.mp a).2.1,(Finset.mem_filter.mp a).2.2,b⟩
  have htr (x) (m : x ∈ P) : NightShift.sees Q x s :=
    (tr _).mp ⟨x,m,rfl⟩
  have hm := NightShift.large (n := n) (δ := δ) (by omega) hL hc hb _ big
  rcases le_or_gt (L^((1:ℝ)/2-ε)) (D.card:ℝ) with h|h
  · exact Or.inl h
  have hD := h.le.trans (Real.rpow_le_rpow_of_exponent_le hL
    (show (1:ℝ)/2-ε ≤ 1/2-2*δ by linarith))
  have hb' := Real.rpow_le_rpow_of_exponent_le hL (show (1:ℝ)-ε ≤ 1-2*δ by linarith)
  obtain ⟨⟨t,ht⟩,_,hf,_,eq⟩ := hcert
  have aux := NightShift.negative h4 h3 h4' hL P Q W U (P ∩ A) hu hx
    Finset.inter_subset_left sub dp dw s hs htr hm C D
  have neg (j) (hj : j ∈ C) (h : 0 < f j) :
      L^((1:ℝ)-ε) ≤ ((C.filter fun i => f i < 0).card:ℝ) :=
    hb'.trans (aux f g eq hD j hj h)
  have pos (j) (hj : j ∈ C) (h : f j < 0) :
      L^((1:ℝ)-ε) ≤ ((C.filter fun i => 0 < f i).card:ℝ) := by
    have r := aux (-f) (-g) (by
      intro z
      have a (p : Prop) [Decidable p] (x : ℤ) : (if p then -x else 0) = -(if p then x else 0) := by split <;> simp
      simp only [Pi.neg_apply,a,Finset.sum_neg_distrib,eq]) hD j hj (by simpa using h)
    simpa using hb'.trans r
  right
  have hp : 0 < L^((1:ℝ)-ε) := by positivity
  rcases lt_or_gt_of_ne (hf t ht) with hn|hn
  · have h := pos t ht hn
    have a := hp.trans_le h
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (C.filter fun i => 0 < f i).card by exact_mod_cast a)
    exact ⟨neg j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2,h⟩
  have h := neg t ht hn
  have a := hp.trans_le h
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (C.filter fun i => f i < 0).card by exact_mod_cast a)
  exact ⟨h,pos j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2⟩
