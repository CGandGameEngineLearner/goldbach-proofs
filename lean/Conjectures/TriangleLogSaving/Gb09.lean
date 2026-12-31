import Conjectures.TriangleLogSaving.Gr02

/- With a positive denominator, each new anchor can be chosen
   at the leftmost unaccounted position. Any deviation forces
   another point of P. The sieve bounds give a closed pattern,
   whose switched certificate has bounded size. -/

namespace R3

noncomputable def ind (A : Finset ℤ) (z : ℤ) : ℝ := if z ∈ A then 1 else 0
noncomputable def cv (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) :=
  ∑ j ∈ C, f j * g (z-j)
def shift (P : Finset ℤ) (t : ℤ) := P.image (fun x => x+t)
def corr (P : Finset ℤ) (w : ℤ → ℝ) (s : ℤ) :=
  ∀ d : ℤ, (∑ p ∈ P, w (p+d)) = ∑ p ∈ P, w (p+(s-d))
def trans (P E : Finset ℤ) (j : ℤ) := ∀ p ∈ P, p + j ∈ E
def single (P E : Finset ℤ) (w : ℤ → ℝ) :=
  ∃ J : Finset ℤ, J.Nonempty ∧ (∀ j ∈ J, trans P E j) ∧
  ∃ f : ℤ → ℝ, (∀ j ∈ J, 0 < f j) ∧ ∀ z : ℤ, w z = cv J f (ind P) z
def paired (P E : Finset ℤ) (w : ℤ → ℝ) (a t : ℤ) (R : Finset ℤ) :=
  R.Nonempty ∧ 0 < a ∧ Disjoint R (shift R a) ∧ P = R ∪ shift R a ∧
  shift R t ⊆ E ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ, w z = c * ind (shift R t) z
def loc (P E : Finset ℤ) (w : ℤ → ℝ) :=
  ∃ X Y : Finset ℤ, X ⊆ P ∧ X.Nonempty ∧ Y ⊆ E ∧
    6*X.card + Y.card ≤ 13 ∧ ∃ v : ℤ → ℝ, (∀ j ∈ Y, 0 < v j) ∧
    ∀ z : ℤ, cv Y v (ind P) z = cv X (ind X) w z
end R3

namespace R3
open Finset

noncomputable def rwExt (E : Finset ℕ) (w : ℕ → ℝ) (z : ℤ) :=
  if z ∈ E.image (fun x : ℕ => (x:ℤ)) then w z.toNat else 0

noncomputable def rcSum (P E : Finset ℕ) (w : ℕ → ℝ) (d : ℤ) : ℝ :=
  ∑ p ∈ P.image (fun x : ℕ => (x:ℤ)), rwExt E w (p+d)

theorem rwExt_sum (E : Finset ℕ) (w : ℕ → ℝ) (z : ℤ) :
    rwExt E w z = ∑ x ∈ E, if (x:ℤ) = z then w x else 0 := by
  unfold rwExt
  split_ifs with h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simp [sum_ite_eq',hx]
  · symm
    exact sum_eq_zero (fun x hx => ite_eq_right (fun e => h (mem_image.mpr ⟨x,hx,e⟩)))

theorem rcSum_abs (P E : Finset ℕ) (w : ℕ → ℝ) (hd : Disjoint P E) (d : ℤ) :
    rcSum P E w d + rcSum P E w (-d) =
    ∑ x ∈ E, ((P.filter fun p => Nat.dist p x = d.natAbs).card:ℝ) * w x := by
  have hi : Set.InjOn (fun x : ℕ => (x:ℤ)) (↑P : Set ℕ) := Nat.cast_injective.injOn
  unfold rcSum
  rw [sum_image hi,sum_image hi]
  simp only [rwExt_sum]
  rw [sum_comm, sum_comm (s := P), ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  rw [← sum_boole, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro p hp
  have hpx : p ≠ x := fun e => disjoint_left.mp hd hp (e.symm ▸ hx)
  unfold Nat.dist
  split_ifs <;> first | omega | simp

theorem rcSum_shift (P Q E : Finset ℕ) (s : ℤ) (w : ℕ → ℝ)
    (ht : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) (d : ℤ) :
    rcSum Q E w d = rcSum P E w (s+d) := by
  have he : Q.image (fun x : ℕ => (x:ℤ)) =
      (P.image (fun x : ℕ => (x:ℤ))).image (fun y => y+s) := by
    ext z
    simpa only [Finset.image_image, mem_image, Function.comp_apply, eq_comm] using (ht z).symm
  unfold rcSum
  rw [he, sum_image (show Set.InjOn (fun y : ℤ => y+s)
    (↑(P.image (fun x : ℕ => (x:ℤ))) : Set ℤ) from fun _ _ _ _ h => add_right_cancel h)]
  simp only [add_assoc]

theorem rcSum_out (n : ℕ) (P E : Finset ℕ) (w : ℕ → ℝ)
    (hp : P ⊆ Finset.Icc 1 n) (he : E ⊆ Finset.Icc 1 n) (d : ℤ)
    (hd : d.natAbs > n) : rcSum P E w d = 0 := by
  apply sum_eq_zero
  intro p hp'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp'
  unfold rwExt
  apply ite_eq_right
  intro h
  obtain ⟨x,hx,hax⟩ := mem_image.mp h
  have := mem_Icc.mp (hp ha)
  have := mem_Icc.mp (he hx)
  omega

theorem periodic_vanish (f : ℤ → ℝ) (s L : ℤ) (hs : s ≠ 0)
    (hf : Function.Periodic f s)
    (hsupp : ∀ d, f d ≠ 0 → d ∈ Icc (-L) L) : ∀ d, f d = 0 := by
  intro d
  by_contra hd
  let T := (Icc (-L) L).filter (fun t => f t ≠ 0)
  have hin (t : ℤ) (ht : f t ≠ 0) : t ∈ T := mem_filter.mpr ⟨hsupp t ht,ht⟩
  have hn : T.Nonempty := ⟨d,hin d hd⟩
  let a := T.max' hn
  have ha : f a ≠ 0 := (mem_filter.mp (T.max'_mem hn)).2
  have hup : f (a+s) ≠ 0 := by rw [hf a]; exact ha
  have hdn : f (a-s) ≠ 0 := by rw [hf.sub_eq a]; exact ha
  have hu : a+s ≤ a := T.le_max' _ (hin _ hup)
  have hl : a-s ≤ a := T.le_max' _ (hin _ hdn)
  omega

theorem validCorr (n : ℕ) (P Q E : Finset ℕ) (s : ℤ) (w : ℕ → ℝ)
    (hp : P ⊆ Finset.Icc 1 n) (hq : Q ⊆ Finset.Icc 1 n) (he : E ⊆ Finset.Icc 1 n)
    (hd : Disjoint (P ∪ Q) E) (hs : s ≠ 0)
    (ht : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hw : ∀ d ∈ Finset.Icc 1 n, ∑ x ∈ E,
      (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
       ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0) :
    corr (P.image fun x : ℕ => (x:ℤ))
      (fun z : ℤ => if z ∈ E.image (fun x : ℕ => (x:ℤ)) then w z.toNat else 0) s := by
  obtain ⟨hdp,hdq⟩ := disjoint_union_left.mp hd
  have allD (d : ℕ) : ∑ x ∈ E,
      (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
       ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0 := by
    by_cases h : d ∈ Icc 1 n
    · exact hw d h
    apply sum_eq_zero
    intro x hx
    have hempty (B : Finset ℕ) (hb : B ⊆ Icc 1 n) (hd' : Disjoint B E) :
        (B.filter fun p => Nat.dist p x = d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hmem
      obtain ⟨hp',heq⟩ := mem_filter.mp hmem
      have hne : p ≠ x := fun e => disjoint_left.mp hd' hp' (e.symm ▸ hx)
      have hxp := mem_Icc.mp (he hx)
      have hpp := mem_Icc.mp (hb hp')
      unfold Nat.dist at heq
      exact h (mem_Icc.mpr (by omega))
    rw [hempty P hp hdp, hempty Q hq hdq, sub_self, zero_mul]
  let C := rcSum P E w
  have hsym (d : ℤ) : C d + C (-d) = C (s+d) + C (s-d) := by
    unfold C
    rw [← rcSum_shift P Q E s w ht d, sub_eq_add_neg, ← rcSum_shift P Q E s w ht (-d),
      rcSum_abs _ _ _ hdp, rcSum_abs _ _ _ hdq]
    have h := allD d.natAbs
    simp only [sub_mul, sum_sub_distrib, sub_eq_zero] at h
    exact h
  let F (d : ℤ) := C d - C (s-d)
  have hf : Function.Periodic F s := by
    intro d
    unfold F
    rw [show s-(d+s) = -d by omega, add_comm d s]
    linarith [hsym d]
  have ht' : ∀ d, F d ≠ 0 → d ∈ Icc (-((n:ℤ)+s.natAbs)) ((n:ℤ)+s.natAbs) := by
    intro d hd'
    by_contra hout
    rw [mem_Icc] at hout
    apply hd'
    unfold F C
    rw [rcSum_out n P E w hp he d (by omega),rcSum_out n P E w hp he (s-d) (by omega),
      sub_self]
  intro d
  exact sub_eq_zero.mp (periodic_vanish F s _ hs hf ht' d)

end R3

namespace R3

theorem step : (open scoped Classical in
∀ η : ℝ, 0 < η → 2*η < 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let cert := fun (w : ℕ → ℝ) (a b : ℝ) =>
 ∃ C H : Finset ℤ, C.Nonempty ∧ H.Nonempty ∧ (C.card:ℝ) ≤ a ∧ (H.card:ℝ) ≤ b ∧
 ∃ f g : ℤ → ℝ, (∀ j ∈ C, f j ≠ 0) ∧ (∀ j ∈ H, g j ≠ 0) ∧
 ∀ z : ℤ, cv C f (ind Pz) z = cv H g (ext w) z
let small := fun w => cert w (L^((3:ℝ)-η)) (L^((1:ℝ)/2-η))
let active := fun w => valid w ∧ (∃ x ∈ E, 0 < w x) ∧ small w
(n:ℝ) < P.card * L^((7:ℝ)-ε) →
∀ w, active w → (∀ z, 0 ≤ ext w z) ∧ (∀ z, z ∉ Ez → ext w z = 0) ∧
    (∃ z, 0 < ext w z) ∧ corr Pz (ext w) s ∧ loc Pz Ez (ext w)) := by
  classical
  intro η hη hη' ε hε
  obtain ⟨n₀,hn₀⟩ := Conjectures.TriangleLogSaving.Gr02 η hη hη' 13 (by decide) ε hε
  refine ⟨n₀,?_⟩
  intro n hn h0 hev L I A B U P Q hP hA hB hQ s hs ht E M J valid cv ind
  have hb := hn₀ n hn h0 hev P Q hP hA hB hQ s hs ht
  simp (config := { zeta := false }) only [GR02.nat_image] at hb ⊢
  intro Pz Ez ext cert small active hlarge w hw
  obtain ⟨⟨hw0,hwM⟩,hwpos,hwsmall⟩ := hw
  have hp : P ⊆ Finset.Icc 1 n := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hA hx)).1).1
  have hq : Q ⊆ Finset.Icc 1 n := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp
      (hB (Finset.mem_union.mpr (Or.inr hx)))).1).1
  have he : E ⊆ Finset.Icc 1 n := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1).1
  have hd : Disjoint (P ∪ Q) E := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    apply (Finset.mem_sdiff.mp hx').2
    rcases Finset.mem_union.mp hx with hy|hy
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hy)))
    · exact Finset.mem_union.mpr (Or.inr hy)
  have hwbad := hb w (fun x hx => (hw0 x hx).1) hwpos hwsmall
  refine ⟨?_,?_,?_,validCorr n P Q E s w hp hq he hd hs ht hwM,?_⟩
  · intro z
    by_cases hz : z ∈ Ez
    · rw [show ext w z = w z.toNat by simp only [ext,ite_eq_left hz]]
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      simpa using (hw0 x hx).1
    · exact le_of_eq (ite_eq_right hz).symm
  · intro z hz
    exact ite_eq_right hz
  · obtain ⟨x,hx,hx'⟩ := hwpos
    have hxz : (x:ℤ) ∈ Ez := Finset.mem_image_of_mem _ hx
    refine ⟨(x:ℤ),?_⟩
    simpa only [ext,ite_eq_left hxz,Int.toNat_natCast] using hx'
  · let localEq := fun (p : ℕ) => ∃ X Y : Finset ℤ, X ⊆ Pz ∧ (p:ℤ) ∈ X ∧ Y ⊆ Ez ∧
       6*X.card + Y.card ≤ 13 ∧ ∃ v : ℤ → ℝ, (∀ j ∈ Y, 0 < v j) ∧
       ∀ z : ℤ, cv Y v (ind Pz) z = cv X (ind X) (ext w) z
    by_contra hneg
    have hall : ∀ p, ¬localEq p := by
      rintro p ⟨X,Y,hX,hpX,hY,hc,v,hv,heq⟩
      exact hneg ⟨X,Y,hX,⟨_,hpX⟩,hY,hc,v,hv,heq⟩
    have heq : @Finset.filter ℕ (fun p => ¬ localEq p)
        (fun _ => Classical.propDecidable _) P = P := by
      ext p
      rw [@Finset.mem_filter ℕ (fun q => ¬ localEq q) (fun _ => Classical.propDecidable _) P p]
      exact and_iff_left (hall p)
    change ((@Finset.filter ℕ (fun p => ¬localEq p)
      (fun _ => Classical.propDecidable _) P).card:ℝ) *
      L^((((13:ℕ):ℝ)+1)/2-ε) ≤ n at hwbad
    rw [heq, show (((13:ℕ):ℝ)+1)/2 = (7:ℝ) by norm_num] at hwbad
    exact (not_le_of_gt hlarge) hwbad

end R3

namespace R3
open Finset
open scoped Classical

noncomputable def zset (S : Finset ℕ) : Finset ℤ := S.image (fun x : ℕ => (x:ℤ))

theorem card_lift (S : Finset ℕ) : (zset S).card = S.card :=
  card_image_of_injective S (f := fun x : ℕ => (x:ℤ)) (fun _ _ h => Int.ofNat_inj.mp h)

theorem mem_lift (S : Finset ℕ) (z : ℤ) :
    z ∈ zset S ↔ ∃ p ∈ S, z = (p:ℤ) := by
  simp only [zset,mem_image,eq_comm]

noncomputable def hits (P E B X Y J : Finset ℤ) :=
  P.filter fun p => (∀ x ∈ X, p+x ∈ P) ∧ (∀ y ∈ Y, p+y ∈ E) ∧ ∀ j ∈ J, p+j ∈ B

def sparse (P E B : Finset ℤ) :=
  (∀ D : Finset ℤ, D.card = 8 → 4 * (hits P E B {0} D ∅).card < P.card) ∧
  (∀ a j : ℤ, 0 < a → 4 * (hits P E B {0,a} {j,a+j} ∅).card < P.card) ∧
  (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → a ≠ b →
    4 * (hits P E B {0,a,b} ∅ ∅).card < P.card)

theorem lift_bound (P E B : Finset ℕ) (n : ℕ) (hP : P ⊆ Icc 1 n)
    (X Y J : Finset ℤ) (L e : ℝ) (hL : 0 < L)
    (h : let check := fun x : ℕ =>
      (∀ a ∈ X, ∃ p ∈ P, (x:ℤ)+a = (p:ℤ)) ∧
      (∀ a ∈ Y, ∃ p ∈ E, (x:ℤ)+a = (p:ℤ)) ∧
      (∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ))
      let S := @Finset.filter ℕ check (fun _ => Classical.propDecidable _) (Finset.Icc 0 n)
      (S.card:ℝ) * L^e ≤ n) :
    ((hits (zset P) (zset E) (zset B) X Y J).card:ℝ) * L^e ≤ n := by
  let check := fun x : ℕ =>
    (∀ a ∈ X, ∃ p ∈ P, (x:ℤ)+a = (p:ℤ)) ∧
    (∀ a ∈ Y, ∃ p ∈ E, (x:ℤ)+a = (p:ℤ)) ∧
    (∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ))
  let S := @Finset.filter ℕ check (fun _ => Classical.propDecidable _) (Finset.Icc 0 n)
  change (S.card:ℝ) * L^e ≤ n at h
  have sub : hits (zset P) (zset E) (zset B) X Y J ⊆ zset S := by
    intro p hp
    obtain ⟨hp,hx,hy,hj⟩ := mem_filter.mp hp
    obtain ⟨x,hxP,rfl⟩ := (mem_lift P p).mp hp
    refine mem_image.mpr ⟨x,?_,rfl⟩
    unfold S
    let _ : DecidablePred check := fun _ => Classical.propDecidable _
    rw [Finset.mem_filter]
    constructor
    · exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp (hP hxP)).2⟩
    · exact ⟨fun a ha => (mem_lift _ _).mp (hx a ha),
        fun a ha => (mem_lift _ _).mp (hy a ha),
        fun a ha => (mem_lift _ _).mp (hj a ha)⟩
  have hb := card_le_card sub
  rw [card_lift] at hb
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb)
    (Real.rpow_nonneg hL.le _)) h

theorem small_count (n k r : ℕ) (L ε e : ℝ) (hL : 1 ≤ L) (hbig : 4 ≤ L^(ε/2))
    (hr : (n:ℝ) < r * L^((7:ℝ)-ε)) (he : 7-ε/2 ≤ e)
    (hk : (k:ℝ)*L^e ≤ n) : 4*k < r := by
  have hpos : 0 < L := by linarith
  have h : ((4:ℝ)*k)*L^((7:ℝ)-ε) < r * L^((7:ℝ)-ε) := by
    refine lt_of_le_of_lt ?_ hr
    calc
      _ = (k:ℝ)*(4*L^((7:ℝ)-ε)) := by ring
      _ ≤ (k:ℝ)*(L^(ε/2)*L^((7:ℝ)-ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbig (by positivity)) (by positivity)
      _ ≤ (k:ℝ)*L^e := by
        rw [← Real.rpow_add hpos]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
          (by positivity)
      _ ≤ n := hk
  exact_mod_cast lt_of_mul_lt_mul_right h (by positivity)

end R3

namespace R3
open Finset
open scoped Classical

def thin (P E B : Finset ℤ) (L ε : ℝ) (n : ℕ) :=
  ∀ a t : ℤ, 0 < a →
  ((hits P E B {0,a} {t} {t}).card:ℝ) * L^((7:ℝ)-ε) ≤ n

theorem sieve (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
    let L := Real.log n
    let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
    let A := I.filter Nat.Prime
    let B := I.filter fun x => (n-x).Prime
    let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
    ∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
    ∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
    let E := U \ (A ∪ P ∪ Q)
    (n:ℝ) < P.card * L^((7:ℝ)-ε) →
    sparse (zset P) (zset E) (zset B) ∧ thin (zset P) (zset E) (zset B) L ε n := by
  have he : 0 < ε/2 := by positivity
  have hg : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hg.eventually_ge_atTop 1)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop he).comp hg).eventually_ge_atTop 4)
  obtain ⟨C,hC⟩ := Conjectures.TriangleLogSaving.Gc07 1 8 0 (by decide) (by decide) _ he
  obtain ⟨D,hD⟩ := Conjectures.TriangleLogSaving.Gc07 2 2 0 (by decide) (by decide) _ he
  obtain ⟨F,hF⟩ := Conjectures.TriangleLogSaving.Gc07 3 0 0 (by decide) (by decide) _ he
  obtain ⟨G,hG⟩ := Conjectures.TriangleLogSaving.Gc07 2 1 1 (by decide) (by decide) _ hε
  refine ⟨N+M+C+D+F+G, ?_⟩
  intro n hn hn0 ev L I A B U P Q hp ha hb hd s hs ht E hr
  have hL : 1 ≤ L := hN n (by omega)
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hbig : 4 ≤ L^(ε/2) := hM n (by omega)
  have hin : P ⊆ Icc 1 n := fun _ hx =>
    (mem_filter.mp (mem_filter.mp (ha hx)).1).1
  have hsmall (X Y : Finset ℤ) (e : ℝ) (hle : 7-ε/2 ≤ e)
      (h : ((hits (zset P) (zset E) (zset B) X Y ∅).card:ℝ) * L^e ≤ n) :
      4 * (hits (zset P) (zset E) (zset B) X Y ∅).card < (zset P).card := by
    rw [card_lift]
    exact small_count _ _ _ L ε e hL hbig hr hle h
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro J hj
    have h := hC n (by omega) hn0 ev P Q hp ha hb hd s hs ht
      {0} J ∅ (by simp) hj rfl (empty_subset _)
    exact hsmall _ _ _ (by norm_num) (lift_bound P E B n hin _ _ _ L _ hl h)
  · intro a j ha'
    have h := hD n (by omega) hn0 ev P Q hp ha hb hd s hs ht
      {0,a} {j,a+j} ∅ (by simp [ha'.ne]) (by simp [show j ≠ a+j by omega])
      rfl (empty_subset _)
    exact hsmall _ _ _ (by norm_num) (lift_bound P E B n hin _ _ _ L _ hl h)
  · intro a b ha' hb' hab
    have h := hF n (by omega) hn0 ev P Q hp ha hb hd s hs ht
      {0,a,b} ∅ ∅ (by simp [Ne.symm ha', Ne.symm hb', hab]) rfl rfl (Subset.refl _)
    exact hsmall _ _ _ (by norm_num) (lift_bound P E B n hin _ _ _ L _ hl h)
  · intro a t ha'
    have h := hG n (by omega) hn0 ev P Q hp ha hb hd s hs ht
      {0,a} {t} {t} (by simp [ha'.ne]) (by simp) (by simp) (Subset.refl _)
    have g := lift_bound P E B n hin {0,a} {t} {t} L _ hl h
    norm_num at g
    exact g
end R3

namespace R3

private theorem finiteStep (F : Finset ℤ) (q : ℤ → Prop)
    (off : ∀ x, x ∉ F → q x)
    (step : ∀ x, (∀ y, y < x → q y) → q x) : ∀ x, q x := by
  classical
  intro x
  by_contra hx
  let T := F.filter (fun y => ¬ q y)
  have ht : T.Nonempty :=
    ⟨x, Finset.mem_filter.mpr ⟨Classical.byContradiction fun h => hx (off x h), hx⟩⟩
  have bad := (Finset.mem_filter.mp (T.min'_mem ht)).2
  apply bad
  apply step
  intro y hy
  by_contra h
  have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Classical.byContradiction fun h' => h (off y h'), h⟩
  exact (not_le_of_gt hy) (T.min'_le y hyT)

private theorem localShift (S : Finset ℤ) (a x : ℤ) :
    x ∈ shift S a ↔ x - a ∈ S := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    simpa using hp
  · intro h
    exact Finset.mem_image.mpr ⟨x-a, h, sub_add_cancel x a⟩

theorem samePair (P : Finset ℤ) (R S : Finset ℤ) (a : ℤ) (ha : 0 < a)
    (hr : P = R ∪ shift R a) (hd : Disjoint R (shift R a))
    (hs : P = S ∪ shift S a) (he : Disjoint S (shift S a)) : R = S := by
  have recMem (D : Finset ℤ) (h : P = D ∪ shift D a)
      (sep : Disjoint D (shift D a)) (z : ℤ) :
      z ∈ D ↔ z ∈ P ∧ z - a ∉ D := by
    rw [h, Finset.mem_union, ← localShift]
    exact ⟨fun hz => ⟨Or.inl hz, Finset.disjoint_left.mp sep hz⟩,
      fun hz => hz.1.resolve_right hz.2⟩
  apply Finset.ext
  apply finiteStep (R ∪ S) (fun z => z ∈ R ↔ z ∈ S)
  · intro z hz
    simp only [Finset.mem_union,not_or] at hz
    simp [hz]
  · intro z ih
    rw [recMem R hr hd z, recMem S hs he z, ih (z-a) (by omega)]

private theorem pairFromRec (P E : Finset ℤ) (w : ℤ → ℝ)
    (hp : P.Nonempty) (hw : ∀ z, 0 ≤ w z) (hz : ∀ z, z ∉ E → w z = 0)
    (a t : ℤ) (ha : 0 < a) (c : ℝ) (hc : 0 < c)
    (h : ∀ z : ℤ, w z + w (z-a) = c * ind P (z-t)) :
    ∃ R : Finset ℤ, paired P E w a t R := by
  classical
  have two : ∀ z, w z = 0 ∨ w z = c := by
    apply finiteStep E
    · exact fun z ho => Or.inl (hz z ho)
    intro z ih
    have e := h z
    by_cases hP : z-t ∈ P
    · simp only [ind, ite_eq_left hP, mul_one] at e
      rcases ih (z-a) (by omega) with h'|h'
      · right
        linarith
      · left
        linarith
    · simp only [ind, ite_eq_right hP, mul_zero] at e
      left
      linarith [hw z, hw (z-a)]
  let R := P.filter (fun x => w (x+t) = c)
  have e (x : ℤ) : w (x+t) + w (x-a+t) = c * ind P x := by
    simpa only [add_sub_cancel_right, show x+t-a = x-a+t by omega] using h (x+t)
  have memR (x : ℤ) : x ∈ R ↔ w (x+t) = c := by
    rw [show R = P.filter (fun y => w (y+t) = c) from rfl, Finset.mem_filter]
    refine ⟨And.right, fun he => ⟨?_, he⟩⟩
    by_contra no
    have eq := e x
    simp only [ind, ite_eq_right no, mul_zero] at eq
    linarith [hw (x-a+t)]
  have sep : Disjoint R (shift R a) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hP : x ∈ P := (Finset.mem_filter.mp hx).1
    have eq := e x
    simp only [ind, ite_eq_left hP, mul_one] at eq
    linarith [(memR x).mp hx, (memR (x-a)).mp ((localShift R a x).mp hy)]
  have unionR : P = R ∪ shift R a := by
    ext x
    rw [Finset.mem_union,localShift,memR,memR]
    have eq := e x
    by_cases hP : x ∈ P
    · simp only [ind, ite_eq_left hP, mul_one] at eq
      refine ⟨fun _ => ?_, fun _ => hP⟩
      rcases two (x+t) with h'|h'
      · right
        linarith
      · exact Or.inl h'
    · simp only [ind, ite_eq_right hP, mul_zero] at eq
      refine ⟨fun hh => (hP hh).elim, fun hh => ?_⟩
      rcases hh with hh|hh
      · exfalso
        linarith [hw (x-a+t)]
      · exfalso
        linarith [hw (x+t)]
  have memW (z : ℤ) : z ∈ shift R t ↔ w z = c := by
    rw [localShift, memR, sub_add_cancel]
  refine ⟨R, ?_, ha, sep, unionR, ?_, c, hc, ?_⟩
  · obtain ⟨x,hx⟩ := hp
    rw [unionR,Finset.mem_union,localShift] at hx
    exact hx.elim (fun hr => ⟨x,hr⟩) (fun hr => ⟨x-a,hr⟩)
  · intro z hW
    by_contra no
    exact hc.ne ((hz z no).symm.trans ((memW z).mp hW))
  · intro z
    by_cases hW : z ∈ shift R t
    · simp only [ind, ite_eq_left hW, mul_one, (memW z).mp hW]
    · simp only [ind, ite_eq_right hW, mul_zero]
      exact (two z).resolve_right (mt (memW z).mpr hW)

theorem dichotomy (P E : Finset ℤ) (w : ℤ → ℝ)
    (hp : P.Nonempty) (hw : ∀ z, 0 ≤ w z)
    (hz : ∀ z, z ∉ E → w z = 0) (hpos : ∃ z, 0 < w z)
    (h : loc P E w) :
    single P E w ∨ ∃ (a t : ℤ) (R : Finset ℤ), paired P E w a t R := by
  classical
  obtain ⟨X,Y,_,hx,_,hsize,v,hv,eq⟩ := h
  have hy : Y.Nonempty := by
    obtain ⟨z,hz'⟩ := hpos
    obtain ⟨x,hx'⟩ := hx
    have hle : ind X x * w (z+x-x) ≤ cv X (ind X) w (z+x) := by
      apply Finset.single_le_sum (f := fun j => ind X j * w (z+x-j)) _ hx'
      intro j hj
      simp only [ind,ite_eq_left hj,one_mul]
      exact hw _
    rw [← eq] at hle
    simp only [ind,ite_eq_left hx',one_mul,add_sub_cancel_right] at hle
    by_contra no
    have empty : Y = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun y hy' => no ⟨y,hy'⟩
    rw [empty] at hle
    simp only [cv, Finset.sum_empty] at hle
    exact (not_le_of_gt hz') hle
  have cx := Finset.card_pos.mpr hx
  have cy := Finset.card_pos.mpr hy
  rcases (show X.card = 1 ∨ X.card = 2 by omega) with h1|h2
  · left
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hxw (z : ℤ) : w z = cv Y v (ind P) (z+x) := by
      rw [eq]
      simp [cv, ind]
    refine ⟨Y.image (fun y => y-x), hy.image _, ?_, fun j => v (j+x), ?_, ?_⟩
    · intro j hj p hP
      obtain ⟨y,hY,rfl⟩ := Finset.mem_image.mp hj
      let z := p + (y-x)
      have hle : v y * ind P (z+x-y) ≤ cv Y v (ind P) (z+x) := by
        apply Finset.single_le_sum _ hY
        intro i hi
        apply mul_nonneg (hv i hi).le
        unfold ind
        split <;> norm_num
      rw [← hxw, show z+x-y = p by dsimp [z]; omega] at hle
      simp only [ind, ite_eq_left hP, mul_one] at hle
      by_contra no
      exact (not_le_of_gt (hv y hY)) (hle.trans_eq (hz z no))
    · intro j hj
      obtain ⟨y,hY,rfl⟩ := Finset.mem_image.mp hj
      simpa only [sub_add_cancel] using hv y hY
    · intro z
      rw [hxw]
      unfold cv
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro y _
        simp only [sub_add_cancel,show z - (y-x) = z+x-y by omega]
      · intro a _ b _ hab
        dsimp at hab
        omega
  · right
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (show Y.card = 1 by omega)
    have ht : ∃ x u : ℤ, x < u ∧ X = {x,u} := by
      obtain ⟨x,u,hne,he⟩ := Finset.card_eq_two.mp h2
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact ⟨x,u,hlt,he⟩
      · exact ⟨u,x,hgt,he.trans (Finset.pair_comm _ _)⟩
    obtain ⟨x,u,hlt,rfl⟩ := ht
    refine ⟨u-x,y-x,pairFromRec P E w hp hw hz (u-x) (y-x) (by omega) (v y)
      (hv y (Finset.mem_singleton_self y)) ?_⟩
    intro z
    have e := (eq (z+x)).symm
    simp only [cv,Finset.sum_singleton,Finset.sum_insert
      (show x ∉ ({u} : Finset ℤ) by simp [hlt.ne]),add_sub_cancel_right] at e
    have ex : ind {x,u} x = 1 := by simp [ind]
    have eu : ind {x,u} u = 1 := by simp [ind]
    rw [ex,eu,one_mul,one_mul,show z+x-u = z-(u-x) by omega,
      show z+x-y = z-(y-x) by omega] at e
    exact e

end R3

namespace R3
open Finset

theorem mirrorSum (P J : Finset ℤ) (f : ℤ → ℝ) (z : ℤ) :
    cv J f (ind P) z = ∑ p ∈ P, if z-p ∈ J then f (z-p) else 0 := by
  calc
    _ = ∑ j ∈ J, ∑ p ∈ P, if z-j = p then f j else 0 := by
      refine sum_congr rfl fun j _ => ?_
      simp [ind, mul_ite]
    _ = ∑ p ∈ P, ∑ j ∈ J, if z-p = j then f j else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by
        split_ifs <;> first | rfl | omega
    _ = _ := by simp

theorem singleMirror (P E : Finset ℤ) (w : ℤ → ℝ) (s : ℤ) (hp : P.Nonempty)
    (h : single P E w) (hc : corr P w s) :
    ∃ J : Finset ℤ, J.Nonempty ∧ (∀ j ∈ J, s-j ∈ J ∧ trans P E j) ∧
      ∃ f : ℤ → ℝ, (∀ j ∈ J, 0 ≤ f j ∧ f j=f (s-j)) ∧ ∀ z : ℤ, w z = cv J f (ind P) z := by
  classical
  obtain ⟨J,hJ,ht,f,hf,hw⟩ := h
  let g : ℤ → ℝ := fun j => if j ∈ J then f j else 0
  have ww (z : ℤ) : w z = ∑ p ∈ P, g (z-p) := (hw z).trans (mirrorSum P J f z)
  have eq (d : ℤ) :
      ∑ u ∈ P ×ˢ P, (g (u.1+d-u.2) - g (s-(u.1+d-u.2))) = 0 := by
    rw [sum_sub_distrib, sum_product, sum_product, sub_eq_zero]
    have H := hc d
    simp only [ww] at H
    rw [H, sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
      rw [show q + (s-d) - p = s-(p+d-q) by omega]
  have sym (j : ℤ) : g j = g (s-j) := by
    by_contra hn
    let A := (J ∪ J.image (fun x => s-x)).filter (fun i => g i ≠ g (s-i))
    have mem (i : ℤ) (hi : g i ≠ g (s-i)) : i ∈ A := by
      apply mem_filter.mpr
      refine ⟨?_,hi⟩
      by_cases h₁ : i ∈ J
      · exact mem_union_left _ h₁
      by_cases h₂ : s-i ∈ J
      · exact mem_union_right _ (mem_image.mpr ⟨s-i,h₂,by omega⟩)
      exact (hi (by simp [g,h₁,h₂])).elim
    have ha : A.Nonempty := ⟨j,mem j hn⟩
    let z := A.min' ha
    let p := P.max' hp
    let q := P.min' hp
    have hz : g z ≠ g (s-z) := (mem_filter.mp (A.min'_mem ha)).2
    have h0 := eq (z-p+q)
    rw [sum_eq_single_of_mem (p,q) (mem_product.mpr ⟨P.max'_mem hp,P.min'_mem hp⟩)] at h0
    · apply hz
      simpa only [show p+(z-p+q)-q = z by omega, sub_eq_zero] using h0
    · rintro ⟨a,b⟩ hab hne
      obtain ⟨h₁,h₂⟩ := mem_product.mp hab
      apply sub_eq_zero.mpr
      by_contra hneq
      have le : z ≤ a+(z-p+q)-b := min'_le _ _ (mem _ hneq)
      have ap : a ≤ p := le_max' _ _ h₁
      have qb : q ≤ b := min'_le _ _ h₂
      exact hne (Prod.ext (by change a = p; omega) (by change b = q; omega))
  have hm (j : ℤ) (hj : j ∈ J) : s-j ∈ J := by
    by_contra hn
    have h0 := sym j
    exact (hf j hj).ne' (by simpa [g,hj,hn] using h0)
  exact ⟨J,hJ,fun j hj => ⟨hm j hj,ht j hj⟩,f,
    fun j hj => ⟨(hf j hj).le,by simpa [g,hj,hm j hj] using sym j⟩,hw⟩

theorem pairMirror (P E : Finset ℤ) (w : ℤ → ℝ) (s a t : ℤ)
    (R : Finset ℤ) (h : paired P E w a t R) (hc : corr P w s) :
    t+t = s+a := by
  obtain ⟨hr,ha,_,he,_,c,hc₀,hw⟩ := h
  let m := R.min' hr
  let M := R.max' hr
  have hm : m ∈ R := R.min'_mem hr
  have hM : M ∈ R := R.max'_mem hr
  have bounds (p : ℤ) (hp : p ∈ P) : m ≤ p ∧ p ≤ M+a := by
    rw [he] at hp
    rcases mem_union.mp hp with hpr|hpr
    · have lo : m ≤ p := min'_le _ _ hpr
      have hi : p ≤ M := le_max' _ _ hpr
      omega
    · obtain ⟨r,hr',rfl⟩ := mem_image.mp hpr
      have lo : m ≤ r := min'_le _ _ hr'
      have hi : r ≤ M := le_max' _ _ hr'
      omega
  have refl (d p r : ℤ) (hp : p ∈ P) (hr' : r ∈ R) (heq : p+d = r+t) :
      m+t-(M+a) ≤ s-d ∧ s-d ≤ M+t-m := by
    have hpos : 0 < ∑ q ∈ P, w (q+d) := by
      refine sum_pos' ?_ ⟨p,hp,?_⟩
      · intro q _
        rw [hw]
        unfold ind
        split <;> positivity
      · have hrt : r+t ∈ shift R t := mem_image.mpr ⟨r,hr',rfl⟩
        simpa [heq, hw, ind, hrt] using hc₀
    rw [hc d] at hpos
    obtain ⟨q,hq,hne⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hmem : q+(s-d) ∈ shift R t := by
      by_contra hh
      exact hne (by simp [hw,ind,hh])
    obtain ⟨u,hu,huq⟩ := mem_image.mp hmem
    change u+t = q+(s-d) at huq
    have hlo : m ≤ u := min'_le _ _ hu
    have hhi : u ≤ M := le_max' _ _ hu
    have hb := bounds q hq
    omega
  have hp₁ : m ∈ P := he.symm ▸ (mem_union_left (shift R a) hm)
  have hp₂ : M+a ∈ P := by
    rw [he]
    exact mem_union_right _ (mem_image.mpr ⟨M,hM,rfl⟩)
  have h₁ := refl (M+t-m) m M hp₁ hM (by omega)
  have h₂ := refl (m+t-(M+a)) (M+a) m hp₂ hm (by omega)
  omega

end R3

namespace R3
open Finset

theorem common_shifts {P E B : Finset ℤ} (hs : sparse P E B) (s : ℤ) (hp : P.Nonempty) :
    ∃ D : Finset ℤ, D.card ≤ 7 ∧ (∀ j ∈ D, s-j ∈ D ∧ trans P E j) ∧
      ∀ w : ℤ → ℝ, single P E w → corr P w s →
      ∃ f : ℤ → ℝ, (∀ j ∈ D, 0 ≤ f j ∧ f j = f (s-j)) ∧
        ∀ z : ℤ, w z = cv D f (ind P) z := by
  classical
  obtain ⟨p,hp₀⟩ := hp
  let D := (E.image (fun x => x-p)).filter fun j => trans P E j ∧ trans P E (s-j)
  have mem (j : ℤ) : j ∈ D ↔ trans P E j ∧ trans P E (s-j) := by
    refine ⟨fun hj => (mem_filter.mp hj).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
    exact mem_image.mpr ⟨p+j,h.1 p hp₀,by omega⟩
  refine ⟨D,?_,?_,?_⟩
  · by_contra h
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show 8 ≤ D.card by omega)
    have sub : P ⊆ hits P E B {0} T ∅ := by
      intro x hx
      refine mem_filter.mpr ⟨hx,?_,fun j hj => ((mem j).mp (ht hj)).1 x hx,?_⟩
      · simpa using hx
      · simp
    have h₁ := card_le_card sub
    have h₂ := hs.1 T hc
    omega
  · intro j hj
    obtain ⟨h₁,h₂⟩ := (mem j).mp hj
    exact ⟨(mem _).mpr ⟨h₂,by simpa using h₁⟩,h₁⟩
  · intro w hw hc
    obtain ⟨J,_,ht,f,hf,hv⟩ := singleMirror P E w s ⟨p,hp₀⟩ hw hc
    have sub : J ⊆ D := fun j hj =>
      (mem _).mpr ⟨(ht j hj).2,(ht _ (ht j hj).1).2⟩
    let g := fun j : ℤ => if j ∈ J then f j else 0
    refine ⟨g,?_,?_⟩
    · intro j _
      by_cases hj : j ∈ J
      · simpa [g,hj,(ht j hj).1] using hf j hj
      · have hsj : s-j ∉ J := fun he => hj (by simpa using (ht _ he).1)
        simp [g,hj,hsj]
    · intro z
      rw [hv]
      unfold cv
      refine Eq.trans (b := ∑ j ∈ J, g j * ind P (z-j)) ?_ (sum_subset sub ?_)
      · exact sum_congr rfl fun j hj => by simp [g,hj]
      · intro j _ hj
        simp [g,hj]

end R3

namespace GB9

theorem gap (B E J : Finset ℕ) (M : ℕ → ℕ → ℝ) : (open scoped Classical in
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
∀ f t i : ℝ, opt E f t i →
∀ w, valid w → t < val w →
  (∃ x ∈ E, 0 < w x) ∧ ¬ ∃ W : Finset ℕ, W ⊆ E ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ E, w x = c * (if x ∈ W then 1 else 0)) := by
  classical
  intro opt valid val f t i hop w hw hgt
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  have hbound : ∀ z, pack z → value z ≤ t := hop.2.2.2.1
  have ht : 0 ≤ t := by
    have h := hbound (fun _ => 0) (by simp [pack])
    simpa [value] using h
  have hwpos : ∃ x ∈ E, 0 < w x := by
    by_contra h
    have hnonpos : val w ≤ 0 := by
      apply Finset.sum_nonpos
      intro x hx
      exact le_of_not_gt (fun hpos => h ⟨x,(Finset.mem_inter.mp hx).1,hpos⟩)
    exact (not_le_of_gt hgt) (hnonpos.trans ht)
  refine ⟨hwpos,?_⟩
  rintro ⟨W,hWE,c,hc,heq⟩
  have hzero (x : ℕ) (hx : x ∈ E) (hxW : x ∉ W) : w x = 0 := by
    rw [heq x hx,ite_eq_right hxW,mul_zero]
  have hne : W.Nonempty := by
    obtain ⟨x,hx,hxpos⟩ := hwpos
    exact ⟨x,Classical.byContradiction fun h => hxpos.ne' (hzero x hx h)⟩
  have hleg : legal W := by
    refine ⟨hWE,?_⟩
    intro d hd
    have hs : (∑ x ∈ W, M d x) * c = 0 := by
      calc
        _ = ∑ x ∈ W, M d x * w x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [heq x (hWE hx),ite_eq_left hx,mul_one]
        _ = ∑ x ∈ E, M d x * w x := Finset.sum_subset hWE
          (fun x hx hn => by rw [hzero x hx hn,mul_zero])
        _ = 0 := hw.2 d hd
    exact (mul_eq_zero.mp hs).resolve_right hc.ne'
  have hmem : W ∈ family :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWE,hne,hleg⟩
  let z : Finset ℕ → ℝ := fun R => if R = W then 1 else 0
  have hp : pack z := by
    constructor
    · intro R _
      unfold z
      split <;> simp
    · intro x _
      rw [Finset.sum_eq_single W]
      · unfold z
        split_ifs <;> simp
      · intro R _ hR
        simp [z,hR]
      · exact fun hn => (hn hmem).elim
  have hv : value z = ((W ∩ B).card:ℝ) := by
    unfold value
    rw [Finset.sum_eq_single W]
    · simp [z]
    · intro R _ hR
      simp [z,hR]
    · exact fun hn => (hn hmem).elim
  have hsub : W ∩ B ⊆ E ∩ B := by
    intro x hx
    obtain ⟨hxW,hxB⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hWE hxW,hxB⟩
  have hval : val w ≤ value z := by
    rw [hv]
    calc
      val w = ∑ x ∈ W ∩ B, w x := by
        symm
        apply Finset.sum_subset hsub
        intro x hx hn
        obtain ⟨hxE,hxB⟩ := Finset.mem_inter.mp hx
        exact hzero x hxE fun hxW => hn (Finset.mem_inter.mpr ⟨hxW,hxB⟩)
      _ ≤ ∑ _x ∈ W ∩ B, (1:ℝ) :=
        Finset.sum_le_sum (fun x hx => (hw.1 x (hWE (Finset.mem_inter.mp hx).1)).2)
      _ = _ := by simp
  exact (not_le_of_gt hgt) (hval.trans (hbound z hp))

end GB9

namespace GB9

open GR02 Finset

private theorem firstGap (C H X Y : Finset ℤ) (f g v : ℤ → ℝ)
    (hv : ∀ y ∉ Y, v y = 0)
    (h : ¬ ∀ z, cv C f (ind X) z = cv H g v z) :
    ∃ z, cv C f (ind X) z ≠ cv H g v z ∧
      ∀ t < z, cv C f (ind X) t = cv H g v t := by
  classical
  let add : ℤ × ℤ → ℤ := fun t => t.1 + t.2
  let F := ((C ×ˢ X).image add) ∪ ((H ×ˢ Y).image add)
  let T := F.filter (fun z => cv C f (ind X) z ≠ cv H g v z)
  have mem (z : ℤ) (hz : cv C f (ind X) z ≠ cv H g v z) : z ∈ T := by
    refine mem_filter.mpr ⟨?_,hz⟩
    by_contra no
    apply hz
    have e1 : cv C f (ind X) z = 0 := by
      apply sum_eq_zero
      intro c hc
      have nx : z-c ∉ X := by
        intro hx
        apply no
        exact mem_union.mpr (.inl (mem_image.mpr
          ⟨(c,z-c),mem_product.mpr ⟨hc,hx⟩,show c+(z-c) = z by omega⟩))
      simp [ind,nx]
    have e2 : cv H g v z = 0 := by
      apply sum_eq_zero
      intro j hj
      have ny : z-j ∉ Y := by
        intro hy
        apply no
        exact mem_union.mpr (.inr (mem_image.mpr
          ⟨(j,z-j),mem_product.mpr ⟨hj,hy⟩,show j+(z-j) = z by omega⟩))
      rw [hv _ ny,mul_zero]
    exact e1.trans e2.symm
  obtain ⟨z,hz⟩ := not_forall.mp h
  have hn : T.Nonempty := ⟨z,mem z hz⟩
  refine ⟨T.min' hn,(mem_filter.mp (T.min'_mem hn)).2,?_⟩
  intro t ht
  by_contra ne
  exact (not_le_of_gt ht) (T.min'_le t (mem t ne))

private theorem recover (P C H X Y : Finset ℤ) (f g w v : ℤ → ℝ)
    (hg : ∀ j ∈ H, 0 < g j) (hw : ∀ j, 0 ≤ w j)
    (he : ∀ z, cv C f (ind P) z = cv H g w z)
    (hv : ∀ y ∉ Y, v y = 0) (p z h₀ : ℤ)
    (hp : ∀ x ∈ X, p+x ∈ P) (hy : ∀ y ∈ Y, w (p+y) = v y)
    (h₀H : h₀ ∈ H) (hmin : ∀ h ∈ H, h₀ ≤ h)
    (hgap : cv C f (ind X) z ≠ cv H g v z)
    (hlead : ∀ t < z, cv C f (ind X) t = cv H g v t)
    (hc : ∀ h ∈ H, ∀ c ∈ C, p+(z-h+h₀-c) ∈ P → z-h+h₀-c ∈ X) :
    0 < w (p+(z-h₀)) - v (z-h₀) ∧
    g h₀ * (w (p+(z-h₀)) - v (z-h₀)) = cv C f (ind X) z - cv H g v z := by
  let u := fun y => w (p+y) - v y
  have hu (y : ℤ) : 0 ≤ u y := by
    by_cases h : y ∈ Y
    · simp [u,hy y h]
    · simpa [u,hv y h] using hw (p+y)
  have eq (h : ℤ) (hh : h ∈ H) :
      cv H g u (z-h+h₀) = cv C f (ind X) (z-h+h₀) - cv H g v (z-h+h₀) := by
    let t := z-h+h₀
    have ex : cv C f (ind X) t = cv C f (ind P) (p+t) := by
      apply sum_congr rfl
      intro c hc'
      have em : t-c ∈ X ↔ p+t-c ∈ P := by
        rw [show p+t-c = p+(t-c) by omega]
        exact ⟨hp _,hc h hh c hc'⟩
      simp only [ind,em]
    change cv H g u t = cv C f (ind X) t - cv H g v t
    rw [ex,he]
    simp only [cv,u,mul_sub,sum_sub_distrib,add_sub_assoc]
  have zero (h : ℤ) (hh : h ∈ H) (hne : h ≠ h₀) : g h * u (z-h) = 0 := by
    have hlt : z-h+h₀ < z := by have := hmin h hh; omega
    have hbound : g h₀ * u (z-h+h₀-h₀) ≤ cv H g u (z-h+h₀) :=
      single_le_sum (f := fun j => g j * u (z-h+h₀-j))
        (fun j hj => mul_nonneg (hg j hj).le (hu _)) h₀H
    rw [eq h hh,hlead _ hlt,sub_self,add_sub_cancel_right] at hbound
    have hzero : u (z-h) = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hbound (hg h₀ h₀H)) (hu _)
    rw [hzero,mul_zero]
  have main := eq h₀ h₀H
  rw [sub_add_cancel] at main
  have e : cv H g u z = g h₀ * u (z-h₀) :=
    sum_eq_single_of_mem h₀ h₀H zero
  rw [e] at main
  refine ⟨?_,main⟩
  apply lt_of_le_of_ne (hu _)
  intro hn
  exact hgap (sub_eq_zero.mp (main.symm.trans (mul_eq_zero_of_right _ hn.symm)))

private def agrees (P X D : Finset ℤ) (p : ℤ) : Prop :=
  (∀ x ∈ X, p+x ∈ P) ∧ ∀ d ∈ D, p+d ∉ P

private theorem expand (P C H X : Finset ℤ) (f g w : ℤ → ℝ)
    (hh : H.Nonempty) (hg : ∀ j ∈ H, 0 < g j) (hw : ∀ j, 0 ≤ w j)
    (he : ∀ z, cv C f (ind P) z = cv H g w z)
    (nc : ¬ ∃ Y : Finset ℤ, Y.card ≤ 8 ∧ closed C H f g X Y)
    (live : ∀ D : Finset ℤ, D.card ≤ 8 * H.card * C.card →
      (∀ d ∈ D, d ∉ X) → ∃ p, agrees P X D p)
    (k : ℕ) (hk : k ≤ 8) :
    ∃ (D Y : Finset ℤ) (v : ℤ → ℝ), D.card ≤ k * H.card * C.card ∧
      (∀ d ∈ D, d ∉ X) ∧ Y.card = k ∧ (∀ y ∈ Y, 0 < v y) ∧
      (∀ y ∉ Y, v y = 0) ∧ ∀ p, agrees P X D p → ∀ y ∈ Y, w (p+y) = v y := by
  classical
  induction k with
  | zero =>
    refine ⟨∅,∅,fun _ => 0,?_⟩
    simp
  | succ k ih =>
    obtain ⟨D,Y,v,hD,hX,hY,hv,hv0,matchY⟩ := ih (by omega)
    have fail : ¬ ∀ z, cv C f (ind X) z = cv H g v z := by
      intro e
      exact nc ⟨Y,by omega,v,fun y hy => (hv y hy).le,hv0,e⟩
    obtain ⟨z,hgap,hlead⟩ := firstGap C H X Y f g v hv0 fail
    let h₀ := H.min' hh
    have hmem : h₀ ∈ H := H.min'_mem hh
    let extra := (((H ×ˢ C).image (fun t => z-t.1+h₀-t.2)).filter (fun d => d ∉ X))
    let D' := D ∪ extra
    have hx' (d : ℤ) (hd : d ∈ D') : d ∉ X := by
      rcases mem_union.mp hd with hd|hd
      · exact hX d hd
      · exact (mem_filter.mp hd).2
    have hcard : D'.card ≤ (k+1) * H.card * C.card := by
      have hext : extra.card ≤ H.card * C.card := by
        refine (card_filter_le _ _).trans (card_image_le.trans ?_)
        exact (card_product H C).le
      exact (card_union_le D extra).trans ((Nat.add_le_add hD hext).trans_eq
        (by ring))
    obtain ⟨r,hr⟩ := live D' (hcard.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ hk))) hx'
    have old (p : ℤ) (hp : agrees P X D' p) : agrees P X D p :=
      ⟨hp.1,fun d hd => hp.2 d (mem_union.mpr (.inl hd))⟩
    have step (p : ℤ) (hp : agrees P X D' p) :
        0 < w (p+(z-h₀)) - v (z-h₀) ∧
        g h₀ * (w (p+(z-h₀)) - v (z-h₀)) = cv C f (ind X) z - cv H g v z := by
      refine recover P C H X Y f g w v hg hw he hv0 p z h₀ hp.1
        (matchY p (old p hp)) hmem (fun h ht => H.min'_le h ht) hgap hlead ?_
      intro h ht c hc hpc
      by_contra hn
      apply hp.2 (z-h+h₀-c) _ hpc
      exact mem_union.mpr (.inr (mem_filter.mpr
        ⟨mem_image.mpr ⟨(h,c),mem_product.mpr ⟨ht,hc⟩,rfl⟩,hn⟩))
    have fresh : z-h₀ ∉ Y := by
      intro hy
      have bad := (step r hr).1
      rw [matchY r (old r hr) _ hy,sub_self] at bad
      exact (lt_irrefl _ bad)
    let v' := fun y : ℤ => if y = z-h₀ then w (r+(z-h₀)) else v y
    refine ⟨D',insert (z-h₀) Y,v',hcard,hx',?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem fresh,hY]
    · intro y hy
      rcases mem_insert.mp hy with h|h
      · subst y
        have good := (step r hr).1
        rw [hv0 _ fresh,sub_zero] at good
        simpa [v'] using good
      · have hn : y ≠ z-h₀ := by intro e; exact fresh (e ▸ h)
        simpa [v',hn] using hv y h
    · intro y hy
      rw [mem_insert,not_or] at hy
      simp [v',hy.1,hv0 y hy.2]
    · intro p hp y hy
      rcases mem_insert.mp hy with h|h
      · subst y
        have e := (step p hp).2.trans (step r hr).2.symm
        have e' := mul_left_cancel₀ (hg h₀ hmem).ne' e
        simpa [v'] using (sub_left_inj.mp e')
      · have hn : y ≠ z-h₀ := by intro e; exact fresh (e ▸ h)
        simpa [v',hn] using matchY p (old p hp) y h

theorem branch (P E C H : Finset ℤ) (f g w : ℤ → ℝ)
    (hh : H.Nonempty) (hg : ∀ j ∈ H, 0 < g j)
    (hw : ∀ j, 0 ≤ w j) (hw0 : ∀ j ∉ E, w j = 0)
    (he : ∀ z, cv C f (ind P) z = cv H g w z) (X : Finset ℤ) :
    (∃ Y : Finset ℤ, Y.card ≤ 8 ∧ closed C H f g X Y) ∨
    ∃ D Y : Finset ℤ, D.card ≤ 8 * H.card * C.card ∧
      (∀ d ∈ D, d ∉ X) ∧ Y.card = 8 ∧
      ∀ p : ℤ, (∀ x ∈ X, p+x ∈ P) →
        (∀ y ∈ Y, p+y ∈ E) ∨ ∃ d ∈ D, p+d ∈ P := by
  classical
  by_cases hc : ∃ Y : Finset ℤ, Y.card ≤ 8 ∧ closed C H f g X Y
  · exact Or.inl hc
  right
  by_contra no
  have live (D : Finset ℤ) (hD : D.card ≤ 8 * H.card * C.card)
      (hd : ∀ d ∈ D, d ∉ X) : ∃ p, agrees P X D p := by
    by_contra bad
    refine no ⟨D, (range 8).image (fun i : ℕ => (i : ℤ)),hD,hd,?_,?_⟩
    · rw [card_image_of_injective _ (fun _ _ h => Int.ofNat_inj.mp h), card_range]
    · intro p hp
      right
      by_contra h
      exact bad ⟨p,hp,fun d h₁ h₂ => h ⟨d,h₁,h₂⟩⟩
  obtain ⟨D,Y,v,hD,hd,hY,hv,_,hmatch⟩ :=
    expand P C H X f g w hh hg hw he hc live 8 le_rfl
  refine no ⟨D,Y,hD,hd,hY,?_⟩
  intro p hp
  by_cases h : ∃ d ∈ D, p+d ∈ P
  · exact Or.inr h
  left
  intro y hy
  have hwv := hmatch p ⟨hp,fun d h₁ h₂ => h ⟨d,h₁,h₂⟩⟩ y hy
  by_contra ho
  exact (hv y hy).ne' (hwv.symm.trans (hw0 _ ho))

end GB9

namespace GB9
open GR02 Finset

private theorem countCost {C H D : Finset ℤ} {η L : ℝ} (hη : 0 < η)
    (hL : 1 ≤ L) (h₁ : 16 ≤ L^η) (hh : (H.card:ℝ) ≤ Real.sqrt L)
    (hc : (C.card:ℝ) ≤ L^((3:ℝ)/2-η)) (hd : D.card ≤ 8 * H.card * C.card) :
    2 * (D.card:ℝ) ≤ L^(2:ℝ) := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hpos := zero_lt_one.trans_le (Real.one_le_rpow hL hη.le)
  rw [Real.sqrt_eq_rpow] at hh
  have ha : (D.card:ℝ) ≤ 8 * (H.card:ℝ) * (C.card:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ 2 * (8 * L^((1:ℝ)/2) * L^((3:ℝ)/2-η)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) hc
        (by positivity) (by positivity))
    _ = 16 * (L^((1:ℝ)/2) * L^((3:ℝ)/2-η)) := by ring
    _ ≤ L^η * (L^((1:ℝ)/2) * L^((3:ℝ)/2-η)) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [← Real.rpow_add hl, ← Real.rpow_add hl]; congr 1; ring

private theorem countUnion {D : Finset ℤ} (F : ℤ → Finset ℕ) {a L : ℝ} {n : ℕ}
    (hl : 0 < L) (hd : 2 * (D.card:ℝ) ≤ L^(2:ℝ))
    (hf : ∀ d ∈ D, ((F d).card:ℝ) * L^(a+2) ≤ n) :
    2 * (((D.biUnion F).card:ℝ) * L^a) ≤ n := by
  have sum : ((D.biUnion F).card:ℝ) * L^(a+2) ≤ (D.card:ℝ) * n := by
    calc
      _ ≤ ((∑ d ∈ D, (F d).card : ℕ):ℝ) * L^(a+2) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)
      _ = ∑ d ∈ D, ((F d).card:ℝ) * L^(a+2) := by rw [Nat.cast_sum, sum_mul]
      _ ≤ ∑ _d ∈ D, (n:ℝ) := sum_le_sum hf
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hl (2:ℝ))
  calc
    _ = 2 * (((D.biUnion F).card:ℝ) * L^(a+2)) := by rw [Real.rpow_add hl]; ring
    _ ≤ 2 * ((D.card:ℝ) * n) := mul_le_mul_of_nonneg_left sum (by norm_num)
    _ = n * (2 * (D.card:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem force (P E C H : Finset ℤ) (f g : ℤ → ℝ) (n : ℕ) (η ε L : ℝ)
    (hη : 0 < η) (hε : 0 < ε) (hL : 1 ≤ L) (h₁ : 16 ≤ L^η)
    (h₂ : 2 ≤ L^(ε/2)) (hh : (H.card:ℝ) ≤ Real.sqrt L)
    (hc : (C.card:ℝ) ≤ L^((3:ℝ)/2-η)) (hsi : sieveAt P E n 12 L ε)
    (hr : (n:ℝ) < ((subsetHits n P E ({0},∅)).card:ℝ)*L^((7:ℝ)-ε))
    (hb : ∀ X : Finset ℤ, (∃ Y : Finset ℤ, Y.card ≤ 8 ∧ closed C H f g X Y) ∨
      ∃ D Y : Finset ℤ, D.card ≤ 8 * H.card * C.card ∧ (∀ d ∈ D, d ∉ X) ∧
      Y.card = 8 ∧ ∀ p : ℤ, (∀ x ∈ X, p+x ∈ P) →
      (∀ y ∈ Y, p+y ∈ E) ∨ ∃ d ∈ D, p+d ∈ P) :
    ∃ X Y : Finset ℤ, 0 ∈ X ∧ X.card ≤ 4 ∧ Y.card ≤ 8 ∧ closed C H f g X Y := by
  classical
  have hl : 0 < L := zero_lt_one.trans_le hL
  by_contra no
  have bound (r : ℕ) (X : Finset ℤ) (hX : 0 ∈ X) (hsize : X.card + r = 5) :
      ((subsetHits n P E (X,∅)).card:ℝ) * L^(2*(X.card:ℝ)+5-ε) ≤ n := by
    induction r generalizing X with
    | zero =>
      have hx : X.card = 5 := by omega
      apply le_trans _ (hsi (X,∅) (by dsimp; omega) (by simp [hx]))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hL
      simp only [weight, hx, card_empty, Nat.cast_zero, Nat.cast_ofNat]
      linarith
    | succ r ih =>
      have hx := card_pos.mpr (show X.Nonempty from ⟨0,hX⟩)
      have hx' : X.card ≤ 4 := by omega
      rcases hb X with ⟨Y,hy,hcl⟩ | ⟨D,Y,hd,hout,hy,hcover⟩
      · exact (no ⟨X,Y,hX,hx',hy,hcl⟩).elim
      let a := 2*(X.card:ℝ)+5-ε
      let F := fun d : ℤ => subsetHits n P E (insert d X,∅)
      have hsub : subsetHits n P E (X,∅) ⊆ subsetHits n P E (X,Y) ∪ D.biUnion F := by
        intro p hp
        simp only [subsetHits, mem_filter] at hp
        rcases hcover p hp.2.1 with h | ⟨d,hd',hp'⟩
        · apply mem_union_left
          simp only [subsetHits, mem_filter]
          exact ⟨hp.1,hp.2.1,h⟩
        · apply mem_union_right
          refine mem_biUnion.mpr ⟨d,hd',?_⟩
          simp only [F, subsetHits, mem_filter]
          refine ⟨hp.1,?_,hp.2.2⟩
          intro x h
          rcases mem_insert.mp h with rfl | h
          · exact hp'
          · exact hp.2.1 x h
      have hleft : 2 * (((subsetHits n P E (X,Y)).card:ℝ) * L^a) ≤ n := by
        have hs := hsi (X,Y) hx (by dsimp; omega)
        have hxr : 1 ≤ (X.card:ℝ) := by exact_mod_cast hx
        calc
          _ ≤ L^(ε/2) * (((subsetHits n P E (X,Y)).card:ℝ) * L^a) :=
            mul_le_mul_of_nonneg_right h₂ (by positivity)
          _ = ((subsetHits n P E (X,Y)).card:ℝ) * L^(ε/2+a) := by
            rw [Real.rpow_add hl]; ring
          _ ≤ _ := by
            apply le_trans _ hs
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.rpow_le_rpow_of_exponent_le hL
            simp only [weight, hy, Nat.cast_ofNat, a]
            linarith
      have hright : 2 * (((D.biUnion F).card:ℝ) * L^a) ≤ n := by
        apply countUnion F hl (countCost hη hL h₁ hh hc hd)
        intro d hd'
        have hm := card_insert_of_notMem (hout d hd')
        have h := ih (insert d X) (mem_insert_of_mem hX) (by omega)
        have he : a + 2 = 2*((insert d X).card:ℝ)+5-ε := by
          simp only [a, hm, Nat.cast_add, Nat.cast_one]
          ring
        rw [he]
        exact h
      have hcard : ((subsetHits n P E (X,∅)).card:ℝ) ≤
          ((subsetHits n P E (X,Y)).card:ℝ) + ((D.biUnion F).card:ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      apply (mul_le_mul_of_nonneg_right hcard (Real.rpow_pos_of_pos hl a).le).trans
      rw [add_mul]
      linarith only [hleft,hright]
  have h := bound 4 {0} (by simp) (by simp)
  apply hr.not_ge
  simpa only [card_singleton, Nat.cast_one, mul_one, show (2:ℝ)+5=7 by norm_num] using h

end GB9

namespace GB9

open GR02 Finset

theorem upgrade (P E C H : Finset ℤ) (f g w : ℤ → ℝ) (L : ℝ)
    (hL : 1 ≤ L) (h8 : 8 ≤ L^((1:ℝ)/4))
    (hC : C.Nonempty) (hH : H.Nonempty)
    (hf : ∀ j ∈ C, f j ≠ 0) (hg : ∀ j ∈ H, 0 < g j)
    (hw0 : ∀ j ∉ E, w j = 0)
    (he : ∀ z, cv C f (ind P) z = cv H g w z)
    (X Y : Finset ℤ) (hx : 0 ∈ X) (hX : X.card ≤ 4) (hY : Y.card ≤ 8)
    (hcl : closed C H f g X Y) :
    ∃ C' H' : Finset ℤ, C'.Nonempty ∧ H'.Nonempty ∧
      (C'.card : ℝ) ≤ L^((3:ℝ)-1/4) ∧ (H'.card : ℝ) ≤ L^((1:ℝ)/2-1/4) ∧
      ∃ f' g' : ℤ → ℝ, (∀ j ∈ C', f' j ≠ 0) ∧ (∀ j ∈ H', g' j ≠ 0) ∧
        ∀ z, cv C' f' (ind P) z = cv H' g' w z := by
  obtain ⟨Z,hZY,hZ,v,hv,eq⟩ :=
    switchCert hC hH hf (fun j hj => (hg j hj).ne') hw0 he hx hcl
  refine ⟨Z,X,hZ,⟨0,hx⟩,?_,?_,v,ind X,fun j hj => (hv j hj).ne',?_,eq⟩
  · have hcard : (Z.card : ℝ) ≤ 8 := by exact_mod_cast (card_le_card hZY).trans hY
    exact hcard.trans (h8.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)))
  · have hcard : (X.card : ℝ) ≤ 4 := by exact_mod_cast hX
    exact hcard.trans ((show (4:ℝ) ≤ 8 by norm_num).trans
      (h8.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))))
  · intro j hj
    simp [ind,hj]

end GB9

namespace GB9
open GR02 Finset

theorem clean (P E : Finset ℤ) (w : ℤ → ℝ) (s : ℤ) (D : Finset ℤ)
    (hd : D.card ≤ 7)
    (hs : ∀ j ∈ D, s-j ∈ D ∧ ∀ p ∈ P, p+j ∈ E)
    (a : ℤ → ℝ) (ha : ∀ j ∈ D, 0 ≤ a j ∧ a j = a (s-j))
    (he : ∀ z, w z = cv D a (ind P) z) :
    ∃ D : Finset ℤ, D.card ≤ 7 ∧
      (∀ j ∈ D, s-j ∈ D ∧ ∀ p ∈ P, p+j ∈ E) ∧
      ∃ a : ℤ → ℝ, (∀ j ∈ D, 0 < a j ∧ a j = a (s-j)) ∧
      ∀ z, w z = cv D a (ind P) z := by
  let D' := D.filter (fun j => 0 < a j)
  have hsub : D' ⊆ D := filter_subset _ _
  refine ⟨D', (card_le_card hsub).trans hd, ?_, a, ?_, ?_⟩
  · intro j hj
    obtain ⟨hjD,hpos⟩ := mem_filter.mp hj
    refine ⟨mem_filter.mpr ⟨(hs j hjD).1, ?_⟩, (hs j hjD).2⟩
    rw [← (ha j hjD).2]
    exact hpos
  · intro j hj
    obtain ⟨hjD,hpos⟩ := mem_filter.mp hj
    exact ⟨hpos,(ha j hjD).2⟩
  · intro z
    rw [he z]
    symm
    unfold cv
    apply sum_subset hsub
    intro j hj hn
    have hnpos : ¬ 0 < a j := fun h => hn (mem_filter.mpr ⟨hj,h⟩)
    rw [le_antisymm (le_of_not_gt hnpos) (ha j hj).1, zero_mul]

end GB9

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Gb09 : (open scoped Classical in
∀ η : ℝ, 0 < η → 2*η < 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let positiveDen := fun (w : ℕ → ℝ) (a b : ℝ) =>
 ∃ C H : Finset ℤ, C.Nonempty ∧ H.Nonempty ∧ (C.card:ℝ) ≤ a ∧ (H.card:ℝ) ≤ b ∧
 ∃ f g : ℤ → ℝ, (∀ j ∈ C, f j ≠ 0) ∧ (∀ j ∈ H, 0 < g j) ∧
 ∀ z : ℤ, cv C f (ind Pz) z = cv H g (ext w) z
(n:ℝ) < P.card * L^((7:ℝ)-ε) →
∀ f t i : ℝ, opt E f t i →
∀ w, valid w → t < val w →
 positiveDen w (L^((3:ℝ)/2-η)) (Real.sqrt L) →
 ∃ D : Finset ℤ, D.card ≤ 7 ∧ (∀ j ∈ D, s-j ∈ D ∧ ∀ p ∈ Pz, p+j ∈ Ez) ∧
 ∃ a : ℤ → ℝ, (∀ j ∈ D, 0 < a j ∧ a j = a (s-j)) ∧
 ∀ z : ℤ, ext w z = cv D a (ind Pz) z) := by
  classical
  intro η hη _ ε hε
  have he : 0 < ε/2 := by positivity
  have hg : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hg.eventually_ge_atTop 1)
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp hg).eventually_ge_atTop 16)
  obtain ⟨N₂,hN₂⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop he).comp hg).eventually_ge_atTop 2)
  obtain ⟨N₃,hN₃⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp hg).eventually_ge_atTop 8)
  obtain ⟨N₄,hN₄⟩ := GR02.uniform Conjectures.TriangleLogSaving.Gc07 12 he
  obtain ⟨N₆,hN₆⟩ := R3.sieve ε hε
  obtain ⟨N₅,hN₅⟩ := R3.step (1/4) (by norm_num) (by norm_num) ε hε
  refine ⟨N+N₁+N₂+N₃+N₄+N₅+N₆,?_⟩
  intro n hn h0 hev L I A B U P Q hp ha hb hd s hs ht E M J opt valid val cv ind
  have hgr := hN₅ n (by omega) h0 hev P Q hp ha hb hd s hs ht
  simp (config := { zeta := false }) only [GR02.nat_image] at hgr ⊢
  intro Pz Ez ext pos hr f t i hop w hw hgt hwc
  have hL : 1 ≤ L := hN n (by omega)
  have h₁ : 16 ≤ L^η := hN₁ n (by omega)
  have h₂ : 2 ≤ L^(ε/2) := hN₂ n (by omega)
  have h₃ : 8 ≤ L^((1:ℝ)/4) := hN₃ n (by omega)
  have hsi : GR02.sieveAt Pz Ez n 12 L ε :=
    hN₄ n (by omega) h0 hev P Q hp ha hb hd s hs ht
  obtain ⟨hwpos,hne⟩ := GB9.gap B E J M f t i hop w hw hgt
  have hw₀ : ∀ z, 0 ≤ ext w z := by
    intro z
    by_cases hz : z ∈ Ez
    · rw [show ext w z = w z.toNat by simp only [ext,ite_eq_left hz]]
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      simpa using (hw.1 x hx).1
    · exact le_of_eq (ite_eq_right hz).symm
  have hw₁ : ∀ z ∉ Ez, ext w z = 0 := fun _ hz => ite_eq_right hz
  have hsub : P ⊆ GR02.subsetHits n Pz Ez ({0},∅) := by
    intro p hpp
    have hpn := (Finset.mem_Icc.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (ha hpp)).1).1).2
    have hpz : (p:ℤ) ∈ Pz := Finset.mem_image_of_mem _ hpp
    simp only [GR02.subsetHits, Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p,hpn⟩,by simp [hpz],by simp⟩
  have hr' : (n:ℝ) < ((GR02.subsetHits n Pz Ez ({0},∅)).card:ℝ)*L^((7:ℝ)-ε) :=
    lt_of_lt_of_le hr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (Real.rpow_nonneg (zero_le_one.trans hL) _))
  obtain ⟨C,H,hC,hH,hc,hh,a,b,hf,hb',heq⟩ := hwc
  obtain ⟨X,Y,hx,hX,hY,hcl⟩ := GB9.force Pz Ez C H a b n η ε L
    hη hε hL h₁ h₂ hh hc hsi hr' (GB9.branch Pz Ez C H a b (ext w) hH hb' hw₀ hw₁ heq)
  have hsm := GB9.upgrade Pz Ez C H a b (ext w) L hL h₃ hC hH hf hb' hw₁ heq X Y hx hX hY hcl
  obtain ⟨hwz,hwout,hwp,hcorr,hloc⟩ := hgr hr w ⟨hw,hwpos,hsm⟩
  have hpz : Pz.Nonempty := hp.image (fun x : ℕ => (x:ℤ))
  rcases R3.dichotomy _ _ _ hpz hwz hwout hwp hloc with hsing | ⟨α,τ,R,hpair⟩
  · obtain ⟨hsp,_⟩ := hN₆ n (by omega) h0 hev P Q hp ha hb hd s hs ht hr
    obtain ⟨D,hD,htD,hcov⟩ := R3.common_shifts hsp s hpz
    obtain ⟨u,hu,hrep⟩ := hcov (ext w) hsing hcorr
    exact GB9.clean Pz Ez (ext w) s D hD htD u hu hrep
  · obtain ⟨_,_,_,_,_,c,hc',hrep⟩ := hpair
    let W := R.image fun x => x+τ
    apply False.elim
    apply hne
    refine ⟨E.filter fun x : ℕ => (x:ℤ) ∈ W, Finset.filter_subset _ _, c, hc', ?_⟩
    intro x hx'
    have hxz : (x:ℤ) ∈ Ez := Finset.mem_image_of_mem _ hx'
    have hh' : ext w (x:ℤ) = c * (if (x:ℤ) ∈ W then (1:ℝ) else 0) := hrep (x:ℤ)
    simp only [ext,ite_eq_left hxz,Int.toNat_natCast] at hh'
    simpa only [Finset.mem_filter,hx',true_and] using hh'
