import Mathlib
import Conjectures.TriangleLogSaving.Gr02
import Conjectures.TriangleLogSaving.Gq01

/-!
# Common classification of the short-certificate cone

With a compulsory translate, the GC07 two-pair and eight-offset bounds give
one symmetric pool for all the positive representations. Otherwise GR02
localizes to a pair of prime offsets and one rough offset. The nonnegative
two-term recurrence forces an exact disjoint tiling by pairs. Reflecting
the extreme correlations fixes the center, and GC07 rules out two distinct
gaps by counting triples. Its mixed prime estimate gives the final score bound.
-/

open Finset
open scoped Classical
noncomputable section
namespace RG3

def pair (P R : Finset ℤ) (a : ℤ) : Prop :=
  R.Nonempty ∧ 0 < a ∧ Disjoint R (R.image fun x => x+a) ∧ P = R ∪ (R.image fun x => x+a)

def full (P E : Finset ℤ) (t : ℤ) : Prop := ∀ p ∈ P, p+t ∈ E

def mono (P E : Finset ℤ) (w : ℤ → ℝ) : Prop :=
  ∃ (R : Finset ℤ) (a t : ℤ), pair P R a ∧ (R.image fun x => x+t) ⊆ E ∧
    ∃ c : ℝ, 0 < c ∧ ∀ z, w z = c * GR02.ind (R.image fun x => x+t) z

def onGrid (P E B : Finset ℕ) (X Y J : Finset ℤ) (x : ℕ) : Prop :=
  (∀ a ∈ X, ∃ p ∈ P, (x:ℤ)+a = (p:ℤ)) ∧
  (∀ a ∈ Y, ∃ p ∈ E, (x:ℤ)+a = (p:ℤ)) ∧
  (∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ))

def sieve (P E B : Finset ℕ) (n : ℕ) (L ε : ℝ) (m u v : ℕ) :=
  ∀ X Y J : Finset ℤ, X.card = m → Y.card = u → J.card = v → J ⊆ Y →
  (((Icc 0 n).filter (onGrid P E B X Y J)).card:ℝ)*L^((3:ℝ)*m+((u:ℝ)+v)/2-ε) ≤ n

def zs (P : Finset ℕ) := P.image (fun x : ℕ => (x:ℤ))

theorem zsize (P : Finset ℕ) : (zs P).card = P.card :=
  card_image_of_injective P Nat.cast_injective

theorem transfer {P E B : Finset ℕ} {n : ℕ} {L ε : ℝ} {m u v : ℕ}
    (hl : 4 ≤ L) (hb : P ⊆ Icc 0 n)
    (hs : sieve P E B n L ε m u v)
    {X Y J A : Finset ℤ} (hm : X.card = m) (hu : Y.card = u) (hv : J.card = v)
    (hj : J ⊆ Y) (hx : 0 ∈ X)
    (h : ∀ z ∈ A, (∀ x ∈ X, z+x ∈ zs P) ∧ (∀ y ∈ Y, z+y ∈ zs E) ∧
      (∀ j ∈ J, z+j ∈ zs B)) :
    (A.card:ℝ)*L^((3:ℝ)*m+((u:ℝ)+v)/2-ε) ≤ n := by
  have hbound (z : ℤ) (hz : z ∈ A) : 0 ≤ z ∧ z ≤ n := by
    have hz' := (h z hz).1 _ hx
    rw [add_zero] at hz'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz'
    have := (mem_Icc.mp (hb hp)).2
    omega
  have hh : A.card ≤ ((Icc 0 n).filter (onGrid P E B X Y J)).card := by
    refine card_le_card_of_injOn Int.toNat ?_ ?_
    · intro z hz
      obtain ⟨h0,hn⟩ := hbound _ hz
      have aux (S : Finset ℕ) (a : ℤ) (he : z+a ∈ zs S) :
          ∃ p ∈ S, (z.toNat:ℤ)+a = (p:ℤ) := by
        obtain ⟨p,hp,eq⟩ := mem_image.mp he
        exact ⟨p,hp,by rw [Int.toNat_of_nonneg h0,← eq]⟩
      have hz' := h z hz
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,fun x hx => aux P x (hz'.1 x hx),
        fun y hy => aux E y (hz'.2.1 y hy), fun j hj => aux B j (hz'.2.2 j hj)⟩
    · intro z hz y hy he
      have := (hbound _ hz).1
      have := (hbound _ hy).1
      omega
  have hl' : 0 < L := by linarith
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity))
    (hs X Y J hm hu hv hj)

theorem triples {P E B : Finset ℕ} {n : ℕ} {L ε : ℝ}
    (hl : 4 ≤ L) (hb : P ⊆ Icc 0 n) (hs : sieve P E B n L ε 3 0 0)
    (X : Finset ℤ) (hx : 0 ∈ X) (hm : X.card = 3) :
    (((zs P).filter fun p => ∀ x ∈ X, p+x ∈ zs P).card:ℝ)*L^((9:ℝ)-ε) ≤ n := by
  rw [show (9:ℝ) = 3*↑(3:ℕ)+(↑(0:ℕ)+(↑(0:ℕ):ℝ))/2 by norm_num]
  exact transfer hl hb hs hm card_empty card_empty (Subset.refl _) hx
    (fun _ hz => ⟨(mem_filter.mp hz).2,by simp⟩)

theorem countW {P E B : Finset ℕ} {n : ℕ} {L ε : ℝ}
    {R : Finset ℤ} {a t : ℤ}
    (hl : 4 ≤ L) (hb : P ⊆ Icc 0 n) (hs : sieve P E B n L ε 2 1 1)
    (hr : pair (zs P) R a) (ht : (R.image fun x => x+t) ⊆ zs E) :
    ((B.filter fun x : ℕ => (x:ℤ) ∈ R.image fun y => y+t).card:ℝ) * L^((7:ℝ)-ε) ≤ n := by
  let A := B.filter fun x : ℕ => (x:ℤ) ∈ R.image fun y => y+t
  let F := fun x : ℕ => (x:ℤ)-t
  have hf : Function.Injective F := fun _ _ h => Int.ofNat_inj.mp (sub_left_inj.mp h)
  have ha := hr.2.1
  have hc : ({0,a} : Finset ℤ).card = 2 := by simp [ha.ne]
  have r : (A.image F).card = A.card := card_image_of_injective A hf
  change (A.card:ℝ) * _ ≤ _
  rw [← r,show (7:ℝ) = 3*↑(2:ℕ)+(↑(1:ℕ)+(↑(1:ℕ):ℝ))/2 by norm_num]
  refine transfer hl hb hs hc (card_singleton t) (card_singleton t) (Subset.refl _)
    (mem_insert_self _ _) ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hxb,hxw⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hyx⟩ := mem_image.mp hxw
  have hxy : F x = y := by unfold F; omega
  have hxe := ht (show (x:ℤ) ∈ R.image (fun z => z+t) from mem_image.mpr ⟨y,hy,hyx⟩)
  have hxb' : (x:ℤ) ∈ zs B := mem_image.mpr ⟨x,hxb,rfl⟩
  rw [hxy]
  refine ⟨?_,by simpa only [mem_singleton,forall_eq,hyx] using hxe,
    by simpa only [mem_singleton,forall_eq,hyx] using hxb'⟩
  intro i hi
  rw [hr.2.2.2]
  rcases mem_insert.mp hi with rfl|hi
  · rw [add_zero]
    exact mem_union_left _ hy
  · rw [mem_singleton.mp hi]
    exact mem_union_right _ (mem_image.mpr ⟨y,hy,rfl⟩)

theorem countFull {P E B : Finset ℕ} {n : ℕ} {L ε : ℝ}
    (hl : 4 ≤ L) (hb : P ⊆ Icc 0 n) (hs : sieve P E B n L ε 1 8 0)
    (hp : (n:ℝ) < ((zs P).card:ℝ)*L^((7:ℝ)-ε))
    (D : Finset ℤ) (hd : ∀ j ∈ D, full (zs P) (zs E) j) :
    D.card ≤ 7 := by
  by_contra! hh
  obtain ⟨S, hS, h8⟩ := exists_subset_card_eq (show 8 ≤ D.card by omega)
  apply hp.not_ge
  rw [show (7:ℝ) = 3*↑(1:ℕ)+(↑(8:ℕ)+(↑(0:ℕ):ℝ))/2 by norm_num]
  refine transfer hl hb hs (card_singleton 0) h8 card_empty (empty_subset S)
    (mem_singleton_self _) ?_
  intro z hz
  exact ⟨by simpa using hz, fun j hj => hd j (hS hj) z hz,by simp⟩

theorem common {P E : Finset ℤ} {s : ℤ}
    (hp : P.Nonempty)
    (hD : ∀ D : Finset ℤ, (∀ j ∈ D, full P E j) → D.card ≤ 7)
    (active : (ℕ → ℝ) → Prop) (ext : (ℕ → ℝ) → ℤ → ℝ)
    (h : ∀ w, active w → ∃ T : Finset ℤ,
       (∀ j ∈ T, s-j ∈ T ∧ full P E j) ∧
       ∃ u : ℤ → ℝ, (∀ j ∈ T, 0 < u j ∧ u j = u (s-j)) ∧
       ∀ z, ext w z = GR02.cv T u (GR02.ind P) z) :
    ∃ D : Finset ℤ, D.card ≤ 7 ∧ (∀ j ∈ D, s-j ∈ D ∧ full P E j) ∧
      ∀ w, active w → ∃ f : ℤ → ℝ, (∀ j ∈ D, 0 ≤ f j ∧ f j = f (s-j)) ∧
        ∀ z, ext w z = GR02.cv D f (GR02.ind P) z := by
  obtain ⟨p,hp⟩ := hp
  let D := (E.image fun x => x-p).filter fun j => full P E j ∧ full P E (s-j)
  have hd (j) : j ∈ D ↔ full P E j ∧ full P E (s-j) := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    exact mem_image.mpr ⟨p+j,h.1 p hp,by omega⟩
  refine ⟨D,hD D (fun j hj => ((hd j).mp hj).1),?_,?_⟩
  · intro j hj
    obtain ⟨hj1,hj2⟩ := (hd j).mp hj
    exact ⟨(hd _).mpr ⟨hj2,by rwa [sub_sub_cancel]⟩,hj1⟩
  intro w hw
  obtain ⟨T,ht,u,hu,heq⟩ := h w hw
  have htD : T ⊆ D := fun j hj => (hd j).mpr ⟨(ht _ hj).2,(ht _ (ht j hj).1).2⟩
  let f := fun j => if j ∈ T then u j else 0
  refine ⟨f,?_,?_⟩
  · intro j _
    by_cases hj : j ∈ T
    · simpa only [f,ite_eq_left hj,ite_eq_left (ht _ hj).1] using
        And.intro (hu _ hj).1.le (hu _ hj).2
    have h' : s-j ∉ T := fun h' => hj (by simpa only [sub_sub_cancel] using (ht _ h').1)
    simp [f,hj,h']
  · intro z
    rw [heq]
    unfold GR02.cv
    calc
      _ = ∑ j ∈ T, f j * GR02.ind P (z-j) :=
        sum_congr rfl fun j hj => by simp [f,hj]
      _ = _ := sum_subset htD (fun j _ hj => by simp [f,hj])

theorem clsShift {R : Finset ℤ} {a z : ℤ} :
    z ∈ R.image (fun x => x+a) ↔ z-a ∈ R := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rwa [add_sub_cancel_right]
  · intro h
    exact mem_image.mpr ⟨z-a,h,sub_add_cancel z a⟩

theorem clsMono {P E : Finset ℤ} {w : ℤ → ℝ} {c : ℝ} {a t : ℤ}
    (hp : P.Nonempty) (ha : 0 < a) (hc : 0 < c)
    (hw : ∀ z, 0 ≤ w z) (hw0 : ∀ z ∉ E, w z = 0)
    (hd : ∀ z, c * GR02.ind P z = w (z+t) + w (z-a+t)) : mono P E w := by
  let u := fun z => w (z+t)
  have inside (z : ℤ) (h : z ∈ P) : c = u z + u (z-a) := by
    simpa only [GR02.ind,ite_eq_left h,mul_one,u] using hd z
  have outside (z : ℤ) (h : z ∉ P) : u z = 0 ∧ u (z-a) = 0 := by
    have e : 0 = u z + u (z-a) := by
      simpa only [GR02.ind,ite_eq_right h,mul_zero,u] using hd z
    have u₁ : 0 ≤ u z := hw _
    have u₂ : 0 ≤ u (z-a) := hw _
    constructor <;> linarith
  have casesU (z : ℤ) : u z = 0 ∨ u z = c := by
    let B := P.filter fun y => ¬ (u y = 0 ∨ u y = c)
    have bad (y : ℤ) (h : ¬ (u y = 0 ∨ u y = c)) : y ∈ B := by
      apply mem_filter.mpr
      refine ⟨?_,h⟩
      by_contra hy
      exact h (.inl (outside y hy).1)
    by_contra hz
    have hb : B.Nonempty := ⟨z,bad _ hz⟩
    let m := B.min' hb
    have hm : m ∈ B := min'_mem B hb
    obtain ⟨hm',hm''⟩ := mem_filter.mp hm
    have hprev : u (m-a) = 0 ∨ u (m-a) = c := by
      by_contra h
      have le : m ≤ m-a := min'_le B _ (bad _ h)
      omega
    have eq := inside _ hm'
    apply hm''
    rcases hprev with h | h
    · right
      linarith
    · left
      linarith
  let R := P.filter fun z => 0 < u z
  have hR (z : ℤ) : z ∈ R ↔ u z = c := by
    constructor
    · intro h
      exact (casesU z).resolve_left (mem_filter.mp h).2.ne'
    · intro h
      apply mem_filter.mpr
      have hz : 0 < u z := h.symm ▸ hc
      exact ⟨by_contra fun h' => hz.ne' (outside z h').1,hz⟩
  have cover (z : ℤ) : z ∈ P ↔ z ∈ R ∨ z-a ∈ R := by
    rw [hR,hR]
    constructor
    · intro h
      have e := inside _ h
      rcases casesU z with h₀ | h₁
      · right
        linarith
      · exact .inl h₁
    · intro h
      by_contra hz
      obtain ⟨h₁,h₂⟩ := outside z hz
      rcases h with h | h <;> linarith
  have hr : R.Nonempty := by
    obtain ⟨z,hz⟩ := hp
    rcases (cover z).mp hz with h | h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  have hdj : Disjoint R (R.image fun z => z+a) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h := inside _ (mem_filter.mp hz).1
    rw [(hR _).mp hz, (hR _).mp (clsShift.mp hz')] at h
    linarith
  have hP : P = R ∪ (R.image fun z => z+a) := by
    ext z
    rw [mem_union,clsShift]
    exact cover z
  have hs (z : ℤ) : z ∈ R.image (fun y => y+t) ↔ w z = c := by
    rw [clsShift, hR]
    simp only [u,sub_add_cancel]
  refine ⟨R,a,t,⟨hr,ha,hdj,hP⟩,?_,c,hc,?_⟩
  · intro z hz
    by_contra h
    exact hc.ne' (((hs _).mp hz).symm.trans (hw0 z h))
  · intro z
    have e : w z = 0 ∨ w z = c := by
      simpa only [u,sub_add_cancel] using casesU (z-t)
    by_cases h : z ∈ R.image (fun y => y+t)
    · rw [GR02.ind,ite_eq_left h,mul_one]
      exact (hs _).mp h
    · rw [GR02.ind,ite_eq_right h,mul_zero]
      exact e.resolve_right (fun r => h ((hs _).mpr r))

theorem classify {P E X Y : Finset ℤ} {w v : ℤ → ℝ}
    (no : X.card ≠ 1) (hp : P.Nonempty) (hx : X.Nonempty)
    (hcard : 6*X.card + Y.card ≤ 13)
    (hw : ∀ z, 0 ≤ w z) (hw0 : ∀ z ∉ E, w z = 0) (hw1 : ∃ z, 0 < w z)
    (hv : ∀ j ∈ Y, 0 < v j)
    (he : ∀ z, GR02.cv Y v (GR02.ind P) z = GR02.cv X (GR02.ind X) w z) :
    mono P E w := by
  obtain ⟨x₀,hx₀⟩ := hx
  have hy : Y.Nonempty := by
    obtain ⟨z,hz⟩ := hw1
    have hi : 0 < GR02.cv X (GR02.ind X) w (z+x₀) := by
      calc
        0 < w z := hz
        _ = GR02.ind X x₀ * w (z+x₀-x₀) := by simp [GR02.ind,hx₀]
        _ ≤ _ := single_le_sum (f := fun x => GR02.ind X x * w (z+x₀-x))
          (fun x h => by simpa only [GR02.ind,ite_eq_left h,one_mul] using hw (z+x₀-x)) hx₀
    rw [← he] at hi
    by_contra h
    rw [GR02.cv,not_nonempty_iff_eq_empty.mp h,sum_empty] at hi
    exact lt_irrefl _ hi
  have nx : 1 ≤ X.card := card_pos.mpr ⟨x₀,hx₀⟩
  have ny : 1 ≤ Y.card := card_pos.mpr hy
  have two : X.card = 2 := by omega
  have one : Y.card = 1 := by omega
  obtain ⟨b,rfl⟩ := card_eq_one.mp one
  obtain ⟨x,y,lt,rfl⟩ : ∃ x y : ℤ, x < y ∧ X = {x,y} := by
    obtain ⟨x,y,ne,h⟩ := card_eq_two.mp two
    rcases lt_or_gt_of_ne ne with h' | h'
    · exact ⟨x,y,h',h⟩
    · exact ⟨y,x,h',h.trans (pair_comm x y)⟩
  apply clsMono (a := y-x) (t := b-x) hp (by omega) (hv b (mem_singleton_self b)) hw hw0
  intro z
  have h := he (z+b)
  rw [GR02.cv,sum_singleton,add_sub_cancel_right,GR02.cv,
    sum_insert (by simp [lt.ne]),sum_singleton] at h
  have e₁ : GR02.ind {x,y} x = 1 := by simp [GR02.ind]
  have e₂ : GR02.ind {x,y} y = 1 := by simp [GR02.ind]
  rw [e₁,e₂,one_mul,one_mul] at h
  rwa [show z+(b-x) = z+b-x by omega, show z-(y-x)+(b-x) = z+b-y by omega]

private theorem unq_down {P R S : Finset ℤ} {a x : ℤ} (hr : pair P R a)
    (hs : pair P S a) (hx : x ∈ R \ S) : x-a ∈ S \ R := by
  obtain ⟨hxR, hxS⟩ := mem_sdiff.mp hx
  have hp : x ∈ P := hr.2.2.2.symm ▸ mem_union.mpr (Or.inl hxR)
  rw [hs.2.2.2] at hp
  obtain ⟨y, hy, he⟩ := mem_image.mp ((mem_union.mp hp).resolve_left hxS)
  have hyR : y ∉ R := fun h =>
    disjoint_left.mp hr.2.2.1 hxR (mem_image.mpr ⟨y, h, he⟩)
  rw [show x-a = y by omega]
  exact mem_sdiff.mpr ⟨hy, hyR⟩

private theorem unq_same {P R S : Finset ℤ} {a : ℤ} (hr : pair P R a)
    (hs : pair P S a) : R = S := by
  let T := R \ S ∪ S \ R
  have hem : ¬ T.Nonempty := by
    intro h
    let w := T.min' h
    have hw : w ∈ T := T.min'_mem h
    have hw' : w-a ∈ T := by
      rcases mem_union.mp hw with h₁ | h₂
      · exact mem_union.mpr (Or.inr (unq_down hr hs h₁))
      · exact mem_union.mpr (Or.inl (unq_down hs hr h₂))
    exact (not_lt_of_ge (T.min'_le _ hw')) (sub_lt_self w hr.2.1)
  ext x
  constructor
  · intro h
    by_contra hx
    exact hem ⟨x, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h, hx⟩))⟩
  · intro h
    by_contra hx
    exact hem ⟨x, mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h, hx⟩))⟩

theorem uniquePair {P R S : Finset ℤ} {a b : ℤ} {N L ε : ℝ}
    (ha : pair P R a) (hb : pair P S b)
    (hL : 4 ≤ L) (hp : N < (P.card:ℝ)*L^((7:ℝ)-ε))
    (hs : ∀ X : Finset ℤ, 0 ∈ X → X.card = 3 →
      ((P.filter fun p => ∀ x ∈ X, p+x ∈ P).card:ℝ) * L^((9:ℝ)-ε) ≤ N) :
    a = b ∧ R = S := by
  have hab : a = b := by
    by_contra h
    have ha0 := ha.2.1
    have hb0 := hb.2.1
    let U := fun t : ℤ => P.filter (fun p => ∀ x ∈ ({0,a,t} : Finset ℤ), p+x ∈ P)
    have cover : R ⊆ U b ∪ U (-b) := by
      intro p hpr
      have hp0 : p ∈ P := by rw [ha.2.2.2]; exact mem_union.mpr (Or.inl hpr)
      have hpa : p+a ∈ P := by
        rw [ha.2.2.2]
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨p, hpr, rfl⟩))
      have hps := hp0
      rw [hb.2.2.2] at hps
      rcases mem_union.mp hps with hS | hS
      · have hpb : p+b ∈ P := by
          rw [hb.2.2.2]
          exact mem_union.mpr (Or.inr (mem_image.mpr ⟨p, hS, rfl⟩))
        exact mem_union.mpr (Or.inl (by simp [U, hp0, hpa, hpb]))
      · obtain ⟨q, hq, he⟩ := mem_image.mp hS
        have hpb : p + -b ∈ P := by
          rw [show p + -b = q by omega, hb.2.2.2]
          exact mem_union.mpr (Or.inl hq)
        exact mem_union.mpr (Or.inr (by simp [U, hp0, hpa, hpb]))
    have hu (t : ℤ) (ht : t ≠ 0) (hta : a ≠ t) :
        ((U t).card : ℝ) * L^((9:ℝ)-ε) ≤ N := by
      apply hs {0,a,t} (by simp)
      rw [card_insert_of_notMem (by simp [ha0.ne, ht.symm]), card_pair_eq_two_iff.mpr hta]
    have h₁ := hu b hb0.ne' h
    have h₂ := hu (-b) (by omega) (by omega)
    have hr : R.card ≤ (U b).card + (U (-b)).card :=
      (card_le_card cover).trans (card_union_le _ _)
    have hpR : P.card ≤ R.card + R.card := by
      rw [ha.2.2.2]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have hcard : (P.card:ℝ) ≤ 2 * (((U b).card:ℝ) + (U (-b)).card) := by
      exact_mod_cast (show P.card ≤ 2 * ((U b).card + (U (-b)).card) by omega)
    have hl : 1 ≤ L := by linarith only [hL]
    have hlp : 0 < L := zero_lt_one.trans_le hl
    have hpow : L ^ ((7:ℝ)-ε) * 4 ≤ L ^ ((9:ℝ)-ε) := by
      calc
        _ ≤ L ^ ((7:ℝ)-ε) * L :=
          mul_le_mul_of_nonneg_left hL (Real.rpow_pos_of_pos hlp _).le
        _ = L ^ ((7:ℝ)-ε+1) := by rw [Real.rpow_add hlp, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith only)
    have h₃ := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg P.card)
    have h₄ := mul_le_mul_of_nonneg_right hcard (Real.rpow_pos_of_pos hlp ((9:ℝ)-ε)).le
    linarith only [hp, h₁, h₂, h₃, h₄]
  subst b
  exact ⟨rfl, unq_same ha hb⟩


private theorem balShift {P Q : Finset ℕ} {s : ℤ} {k : ℕ}
    (hk : (k : ℤ) = s)
    (h : ∀ z : ℤ, (∃ p ∈ P, z = (p : ℤ) + s) ↔ ∃ q ∈ Q, z = (q : ℤ)) :
    Q = P.image (fun p => p + k) := by
  ext q
  have he : (∃ x ∈ Q, (q : ℤ) = (x : ℤ)) ↔ q ∈ Q := by simp
  rw [← he, ← h, mem_image]
  exact exists_congr fun p => and_congr_right fun _ => by omega

-- Following the extremal-difference idea in TriangleLogSaving.Gq08,
-- a single pair in the product is responsible for the first nonzero term.
private theorem balCancel {P : Finset ℕ} {B : Finset ℤ} {g : ℤ → ℝ}
    (hp : P.Nonempty) (hsupp : ∀ z, g z ≠ 0 → z ∈ B)
    (hsum : ∀ d : ℤ, ∑ a ∈ P ×ˢ P, g ((a.1 : ℤ) + d - a.2) = 0) :
    ∀ z, g z = 0 := by
  intro z
  by_contra hz
  let S := B.filter fun i => g i ≠ 0
  have hs : S.Nonempty := ⟨z, mem_filter.mpr ⟨hsupp z hz, hz⟩⟩
  let j := S.min' hs
  let p := P.max' hp
  let q := P.min' hp
  let d := j - p + q
  have lone : ∀ a ∈ P ×ˢ P, a ≠ (p, q) → g ((a.1 : ℤ) + d - a.2) = 0 := by
    rintro ⟨x, y⟩ hxy ne
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have xp : x ≤ p := le_max' P _ hx
    have qy : q ≤ y := min'_le P _ hy
    change g ((x : ℤ) + d - y) = 0
    by_contra hn
    have lb : j ≤ (x : ℤ) + d - y :=
      min'_le S _ (mem_filter.mpr ⟨hsupp _ hn, hn⟩)
    dsimp only [d] at lb
    exact ne (Prod.ext (show x = p by omega) (show y = q by omega))
  have atMin := hsum d
  rw [sum_eq_single_of_mem (p, q) (mem_product.mpr ⟨P.max'_mem hp, P.min'_mem hp⟩) lone] at atMin
  change g ((p : ℤ) + d - q) = 0 at atMin
  rw [show (p : ℤ) + d - q = j by unfold d; omega] at atMin
  exact (mem_filter.mp (S.min'_mem hs)).2 atMin

private theorem reflect {P Q E : Finset ℕ} {s : ℤ} {n : ℕ} {w : ℕ → ℝ}
    (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (hs : s ≠ 0)
    (heq : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hw : ∀ d ∈ Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0)
    (d : ℤ) : ∑ p ∈ P, GQ1.extW E w ((p : ℤ) + d) =
      ∑ p ∈ P, GQ1.extW E w ((p : ℤ) + (s - d)) := by
  by_cases pos : 0 < s
  · have shift := balShift (Int.toNat_of_nonneg pos.le) heq
    have eq := (GQ1.balance (by omega : 0 < s.toNat) shift hb w).mp hw d
    rwa [Int.toNat_of_nonneg pos.le] at eq
  let k := (-s).toNat
  have hk : (k : ℤ) = -s := by unfold k; omega
  have shift : P = Q.image (fun q => q + k) := by
    apply balShift hk
    intro z
    refine Iff.trans ?_ ((heq (z + s)).symm.trans ?_)
    · exact exists_congr fun p => and_congr_right fun _ => by omega
    exact exists_congr fun p => and_congr_right fun _ => by omega
  have box : Q ∪ P ∪ E ⊆ Icc 0 n := by rwa [union_comm Q P]
  have symm : GQ1.Sym Q k (GQ1.extW E w) := by
    apply (GQ1.balance (by omega : 0 < k) shift box w).mp
    intro i hi
    rw [← neg_eq_zero, ← sum_neg_distrib]
    simpa only [← neg_mul, neg_sub] using hw i hi
  have eq := symm ((k : ℤ) + d)
  rw [show (k : ℤ) - (k + d) = k + (s - d) by omega] at eq
  rw [shift, sum_image (fun _ _ _ _ e => Nat.add_right_cancel e),
    sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
  simpa only [Nat.cast_add, add_assoc] using eq

theorem center {P Q E : Finset ℕ} {s : ℤ} {n : ℕ} {w : ℕ → ℝ}
    {R : Finset ℤ} {a t : ℤ} {c : ℝ}
    (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (hs : s ≠ 0)
    (heq : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hw : ∀ d ∈ Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0)
    (hp : pair (P.image fun p : ℕ => (p:ℤ)) R a) (hc : 0 < c)
    (hr : ∀ z, GQ1.extW E w z = c * GR02.ind (R.image fun x => x+t) z) :
    t+t = s+a := by
  have ctrBalance := reflect hb hs heq hw
  let A := P.image fun p : ℕ => (p : ℤ)
  have reflDiff (r x : ℤ) (rr : r ∈ R) (xx : x ∈ A) :
      ∃ y ∈ A, ∃ z ∈ R, y + (s - (r + t - x)) = z + t := by
    obtain ⟨p, pp, e⟩ := mem_image.mp xx
    let d := r + t - x
    have hpos : 0 < ∑ q ∈ P, GQ1.extW E w ((q : ℤ) + d) := by
      refine sum_pos' ?_ ⟨p, pp, ?_⟩
      · intro q _
        rw [hr, GR02.ind]
        split <;> positivity
      · have hmem : (p : ℤ) + d ∈ R.image (fun z => z + t) :=
          mem_image.mpr ⟨r, rr, by unfold d; omega⟩
        rw [hr, GR02.ind, ite_eq_left hmem, mul_one]
        exact hc
    rw [ctrBalance] at hpos
    by_contra hn
    apply hpos.ne'
    refine sum_eq_zero fun q hq => ?_
    have hnot : (q : ℤ) + (s - d) ∉ R.image (fun z => z + t) := by
      intro h
      obtain ⟨z, hz, ez⟩ := mem_image.mp h
      exact hn ⟨q, mem_image_of_mem _ hq, z, hz, ez.symm⟩
    rw [hr, GR02.ind, ite_eq_right hnot, mul_zero]
  obtain ⟨hrn, ha, _, hpair⟩ := hp
  let lo := R.min' hrn
  let hi := R.max' hrn
  have rlo : lo ∈ R := R.min'_mem hrn
  have rhi : hi ∈ R := R.max'_mem hrn
  change A = R ∪ R.image (fun x => x + a) at hpair
  have low : lo ∈ A := hpair.symm ▸ mem_union_left _ rlo
  have high : hi + a ∈ A := hpair.symm ▸ mem_union_right _ (mem_image_of_mem _ rhi)
  have bounds (y : ℤ) (hy : y ∈ A) : lo ≤ y ∧ y ≤ hi + a := by
    rw [hpair] at hy
    rcases mem_union.mp hy with h | h
    · exact ⟨min'_le _ _ h, (show y ≤ hi from le_max' _ _ h).trans (by omega)⟩
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      have hz₁ : lo ≤ z := min'_le _ _ hz
      have hz₂ : z ≤ hi := le_max' _ _ hz
      omega
  obtain ⟨y, hy, z, hz, eq⟩ := reflDiff lo (hi + a) rlo high
  obtain ⟨y', hy', z', hz', eq'⟩ := reflDiff hi lo rhi low
  have yl := (bounds _ hy).1
  have yh := (bounds _ hy').2
  have zh : z ≤ hi := le_max' _ _ hz
  have zl : lo ≤ z' := min'_le _ _ hz'
  omega

theorem symmRep {P Q E : Finset ℕ} {s : ℤ} {n : ℕ} {w : ℕ → ℝ}
    {T : Finset ℤ} {u : ℤ → ℝ}
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (hs : s ≠ 0)
    (heq : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hw : ∀ d ∈ Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0)
    (hu : ∀ j ∈ T, 0 < u j)
    (hr : ∀ z, GQ1.extW E w z = ∑ q ∈ P, if z-(q:ℤ) ∈ T then u (z-q) else 0) :
    ∀ j ∈ T, s-j ∈ T ∧ u j = u (s-j) := by
  have bal := reflect hb hs heq hw
  let v : ℤ → ℝ := fun j => if j ∈ T then u j else 0
  let g : ℤ → ℝ := fun j => v j - v (s - j)
  have supp (z : ℤ) (hz : g z ≠ 0) : z ∈ T ∪ T.image (fun j => s - j) := by
    by_cases h : z ∈ T
    · exact mem_union_left _ h
    by_cases h' : s - z ∈ T
    · exact mem_union_right _ (mem_image.mpr ⟨_, h', by omega⟩)
    exact (hz (by simp [g, v, h, h'])).elim
  have total (d : ℤ) : ∑ a ∈ P ×ˢ P, g ((a.1 : ℤ) + d - a.2) = 0 := by
    rw [sum_product]
    simp only [g, sum_sub_distrib, sub_eq_zero]
    have h := bal d
    simp only [hr] at h
    refine h.trans ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    exact congrArg v (by omega)
  intro j hj
  have eq := sub_eq_zero.mp (balCancel hp supp total j)
  have hj' : s - j ∈ T := by
    by_contra hn
    exact (hu j hj).ne' (by simpa [v, hj, hn] using eq)
  exact ⟨hj', by simpa [v, hj, hj'] using eq⟩

theorem getLocal {P : Finset ℕ} {E : Finset ℤ} {w : ℤ → ℝ} {L ε N : ℝ}
    (hp : N < (P.card:ℝ)*L^((7:ℝ)-ε))
    (h : ((@Finset.filter ℕ (fun p => ¬ GR02.localized (zs P) E w 13 p)
      (fun _ => Classical.propDecidable _) P).card:ℝ) *
      L^(((↑(13:ℕ):ℝ)+1)/2-ε) ≤ N) :
    ∃ p : ℕ, GR02.localized (zs P) E w 13 p := by
  by_contra! hno
  have hf : (@Finset.filter ℕ (fun p => ¬ GR02.localized (zs P) E w 13 p)
      (fun _ => Classical.propDecidable _) P) = P := by
    ext x
    simp [hno]
  rw [show ((↑(13:ℕ):ℝ)+1)/2 = 7 by norm_num, hf] at h
  exact hp.not_ge h

theorem castCount (B : Finset ℕ) (W : Finset ℤ) :
    (B.filter fun x => (x:ℤ) ∈ W).card =
      (B.filter fun x : ℕ => (x:ℤ) ∈ W).card := by
  rw [← zsize (B.filter fun x : ℕ => (x:ℤ) ∈ W)]
  congr 1
  ext z
  simp [zs,Finset.pure_def]
  aesop

theorem choosePairs {P E B : Finset ℕ} {s : ℤ} {n : ℕ} {L ε : ℝ}
    (hl : 4 ≤ L) (hb : P ⊆ Icc 0 n)
    (hs : sieve P E B n L ε 3 0 0) (hs' : sieve P E B n L ε 2 1 1)
    (hp : (n:ℝ) < ((zs P).card:ℝ)*L^((7:ℝ)-ε))
    (active : (ℕ → ℝ) → Prop) (ext : (ℕ → ℝ) → ℤ → ℝ)
    (hex : ∃ w, active w)
    (h : ∀ w, active w → ∃ (R : Finset ℤ) (a t : ℤ), pair (zs P) R a ∧
      t+t = s+a ∧ (R.image fun x => x+t) ⊆ zs E ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z, ext w z = c * GR02.ind (R.image fun x => x+t) z) :
    ∃ R : Finset ℤ, ∃ a t : ℤ, R.Nonempty ∧ 0 < a ∧ t+t = s+a ∧
      Disjoint R (R.image fun x => x+a) ∧ zs P = R ∪ (R.image fun x => x+a) ∧
      let W := R.image fun x => x+t
      W ⊆ zs E ∧ ((B.filter fun x => (x:ℤ) ∈ W).card:ℝ)*L^((7:ℝ)-ε) ≤ n ∧
      ∀ w, active w → ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ, ext w z = c * GR02.ind W z := by
  obtain ⟨w,hw⟩ := hex
  obtain ⟨R,a,t,ha,ht,hR,_⟩ := h w hw
  refine ⟨R,a,t,ha.1,ha.2.1,ht,ha.2.2.1,ha.2.2.2,hR,?_,?_⟩
  · rw [castCount]
    exact countW hl hb hs' ha hR
  intro u hu
  obtain ⟨S,b,r,hb',hr,_,hS⟩ := h u hu
  obtain ⟨rfl,rfl⟩ := uniquePair ha hb' hl hp (triples hl hb hs)
  rw [show t = r by omega]
  exact hS

def positive (P E : Finset ℤ) (s : ℤ) (w : ℤ → ℝ) : Prop :=
  ∃ T : Finset ℤ, (∀ j ∈ T, s-j ∈ T ∧ full P E j) ∧
    ∃ u : ℤ → ℝ, (∀ j ∈ T, 0 < u j ∧ u j = u (s-j)) ∧
      ∀ z, w z = GR02.cv T u (GR02.ind P) z

theorem oneRep {P Q E : Finset ℕ} {s : ℤ} {n : ℕ} {w : ℕ → ℝ}
    {Y : Finset ℤ} {v : ℤ → ℝ} {x : ℤ} {W : ℤ → ℝ}
    (hp : P.Nonempty) (hb : P ∪ Q ∪ E ⊆ Icc 0 n) (hs : s ≠ 0)
    (heq : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hw : ∀ d ∈ Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0)
    (hext : ∀ z, GQ1.extW E w z = W z) (hw0 : ∀ z ∉ zs E, W z = 0)
    (hv : ∀ j ∈ Y, 0 < v j)
    (he : ∀ z, GR02.cv Y v (GR02.ind (zs P)) z = GR02.cv {x} (GR02.ind {x}) W z) :
    positive (zs P) (zs E) s W := by
  let T := Y.image fun y => y-x
  let u : ℤ → ℝ := fun j => v (j+x)
  have hu (j) (hj : j ∈ T) : 0 < u j := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    simpa [u] using hv _ hy
  have hr (z) : W z = GR02.cv T u (GR02.ind (zs P)) z := by
    have h := he (z+x)
    rw [GR02.cv,GR02.cv,sum_singleton,add_sub_cancel_right,
      show GR02.ind {x} x = 1 by simp [GR02.ind], one_mul] at h
    rw [← h,GR02.cv,sum_image (fun _ _ _ _ e => sub_left_inj.mp e)]
    refine sum_congr rfl fun j _ => ?_
    simp only [u,sub_add_cancel,show z-(j-x) = z+x-j by omega]
  have hr' (z) : GQ1.extW E w z = ∑ p ∈ P, if z-(p:ℤ) ∈ T then u (z-p) else 0 := by
    rw [hext,hr,GR02.cv]
    symm
    calc
      _ = ∑ p ∈ zs P, ∑ j ∈ T, if j = z-p then u j else 0 := by
        rw [zs,sum_image (Nat.cast_injective (R := ℤ)).injOn]
        refine sum_congr rfl fun p _ => ?_
        simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        have key (p : ℤ) : j = z-p ↔ p = z-j := by omega
        simp [key,GR02.ind]
  have sy := symmRep hp hb hs heq hw hu hr'
  refine ⟨T,?_,u,fun j hj => ⟨hu j hj,(sy j hj).2⟩,hr⟩
  intro j hj
  refine ⟨(sy j hj).1,?_⟩
  intro p hp'
  by_contra h
  apply (show 0 < W (p+j) from ?_).ne' (hw0 _ h)
  rw [hr, GR02.cv]
  refine sum_pos' (fun i hi => mul_nonneg (hu _ hi).le ?_) ⟨j,hj,?_⟩
  · unfold GR02.ind
    split <;> norm_num
  · simpa [GR02.ind,hp'] using hu _ hj

theorem separate {P E B : Finset ℕ} {n : ℕ} {L ε : ℝ}
    {R : Finset ℤ} {a t : ℤ}
    (hl : 4 ≤ L) (hl' : 2 ≤ L^(ε/2)) (hb : P ⊆ Icc 0 n)
    (hs : sieve P E B n L (ε/2) 2 2 0)
    (hp : (n:ℝ) < ((zs P).card:ℝ)*L^((7:ℝ)-ε))
    (ht : full (zs P) (zs E) t) (ha : pair (zs P) R a) : False := by
  have h : (R.card:ℝ) * L^((7:ℝ)-ε/2) ≤ n := by
    rw [show (7:ℝ) = 3*↑(2:ℕ)+(↑(2:ℕ)+(↑(0:ℕ):ℝ))/2 by norm_num]
    have hc : ({0,a} : Finset ℤ).card = 2 := by simp [ha.2.1.ne]
    have hd : ({t,a+t} : Finset ℤ).card = 2 := by simp [ne_of_lt (show t < a+t by
      have := ha.2.1
      omega)]
    refine transfer hl hb hs hc hd card_empty (empty_subset _) (mem_insert_self _ _) ?_
    intro z hz
    have h1 : z ∈ zs P := ha.2.2.2.symm ▸ mem_union_left _ hz
    have h2 : z+a ∈ zs P := by
      rw [ha.2.2.2]
      exact mem_union_right _ (mem_image.mpr ⟨z,hz,rfl⟩)
    refine ⟨?_,?_,by simp⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [add_zero]
      · rwa [mem_singleton.mp hj]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ht z h1
      · rw [mem_singleton.mp hj,← add_assoc]
        exact ht _ h2
  have hc : ((zs P).card:ℝ) ≤ (R.card:ℝ) * 2 := by
    have hcc : (zs P).card ≤ R.card * 2 := by
      rw [ha.2.2.2]
      exact (card_union_le _ _).trans (by rw [mul_two]; exact Nat.add_le_add_left card_image_le _)
    exact_mod_cast hcc
  have hpL : 0 < L := by linarith
  apply hp.not_ge
  calc
    _ ≤ (R.card:ℝ)*L^(ε/2)*L^((7:ℝ)-ε) :=
      mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hl' (by positivity))) (by positivity)
    _ = (R.card:ℝ)*L^((7:ℝ)-ε/2) := by
      rw [mul_assoc,← Real.rpow_add hpL,show ε/2+(7-ε) = 7-ε/2 by ring]
    _ ≤ _ := h

end RG3
end

open Filter


theorem Conjectures.TriangleLogSaving.Gr03 : (open scoped Classical in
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
(∃ D : Finset ℤ, D.card ≤ 7 ∧ (∀ j ∈ D, s-j ∈ D ∧ ∀ p ∈ Pz, p+j ∈ Ez) ∧
 ∀ w, active w → ∃ f : ℤ → ℝ, (∀ j ∈ D, 0 ≤ f j ∧ f j = f (s-j)) ∧
   ∀ z : ℤ, ext w z = cv D f (ind Pz) z) ∨
(∃ R : Finset ℤ, ∃ a t : ℤ, R.Nonempty ∧ 0 < a ∧ t+t = s+a ∧
 Disjoint R (R.image fun x => x+a) ∧ Pz = R ∪ (R.image fun x => x+a) ∧
 let W := R.image fun x => x+t
 W ⊆ Ez ∧ ((B.filter fun x => (x:ℤ) ∈ W).card:ℝ)*L^((7:ℝ)-ε) ≤ n ∧
 ∀ w, active w → ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ, ext w z = c * ind W z)) := by
  classical
  intro η ηp ηs ε εp
  obtain ⟨M,hM⟩ := Conjectures.TriangleLogSaving.Gr02 η ηp ηs 13 (by decide) ε εp
  obtain ⟨N,hN⟩ := Conjectures.TriangleLogSaving.Gc07 2 2 0 (by decide) (by decide) (ε/2) (half_pos εp)
  obtain ⟨A₀,h8⟩ := Conjectures.TriangleLogSaving.Gc07 1 8 0 (by decide) (by decide) ε εp
  obtain ⟨B₀,h3⟩ := Conjectures.TriangleLogSaving.Gc07 3 0 0 (by decide) (by decide) ε εp
  obtain ⟨C₀,h2⟩ := Conjectures.TriangleLogSaving.Gc07 2 1 1 (by decide) (by decide) ε εp
  have lim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N,eventually_ge_atTop A₀,
    eventually_ge_atTop B₀,eventually_ge_atTop C₀,lim.eventually (eventually_ge_atTop 4),
    ((tendsto_rpow_atTop (half_pos εp)).comp lim).eventually (eventually_ge_atTop 2)]
    with n hm hn hA hB hC hL hL'
  intro hmin hev L I A B U P Q hp hpa hpq hqa s hs heq E Mx J valid cv ind Pz Ez ext cert
    small active hp'
  have ep : Pz = RG3.zs P := GR02.nat_image _
  have ee : Ez = RG3.zs E := GR02.nat_image _
  have hP : (RG3.zs P).Nonempty := hp.image _
  have hb : P ∪ Q ∪ E ⊆ Finset.Icc 0 n := by
    intro x hx
    have hi : x ∈ I := by
      rcases Finset.mem_union.mp hx with h1|h1
      · exact (Finset.mem_filter.mp (hpq h1)).1
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2⟩
  have hpb : P ⊆ Finset.Icc 0 n := fun x hx =>
    hb (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hpz : (n:ℝ) < ((RG3.zs P).card:ℝ) * L^((7:ℝ)-ε) := by
    rw [RG3.zsize]
    exact hp'
  have h8' : RG3.sieve P E B n L ε 1 8 0 := h8 n hA hmin hev P Q hp hpa hpq hqa s hs heq
  have h3' : RG3.sieve P E B n L ε 3 0 0 := h3 n hB hmin hev P Q hp hpa hpq hqa s hs heq
  have h2' : RG3.sieve P E B n L ε 2 1 1 := h2 n hC hmin hev P Q hp hpa hpq hqa s hs heq
  by_cases hex : ∃ w, active w
  case neg =>
    exact Or.inl ⟨∅,by simp,by simp,fun w hw => False.elim (hex ⟨w,hw⟩)⟩
  have h22 : RG3.sieve P E B n L (ε/2) 2 2 0 := hN n hn hmin hev P Q hp hpa hpq hqa s hs heq
  have dich (w : ℕ → ℝ) (hw' : active w) :
      RG3.positive (RG3.zs P) (RG3.zs E) s (ext w) ∨
      ∃ (R : Finset ℤ) (a t : ℤ), RG3.pair (RG3.zs P) R a ∧
        t+t = s+a ∧ (R.image fun x => x+t) ⊆ RG3.zs E ∧ ∃ c : ℝ, 0 < c ∧
        ∀ z, ext w z = c * GR02.ind (R.image fun x => x+t) z := by
    obtain ⟨hw,hw1,hwc⟩ := hw'
    have hloc := hM n hm hmin hev P Q hp hpa hpq hqa s hs heq w
      (fun x hx => (hw.1 x hx).1) hw1 hwc
    simp (config := { zeta := false }) only [GR02.nat_image] at hloc
    have hext : ext w = fun z : ℤ => if z ∈ RG3.zs E then w z.toNat else 0 := by
      unfold ext
      rw [ee]
    obtain ⟨p,X,Y,_,hx,_,hc,v,hv,hve⟩ := RG3.getLocal
      (P := P) (E := RG3.zs E) (w := ext w) hp' (by rw [hext]; exact hloc)
    have hnn (z : ℤ) : 0 ≤ ext w z := by
      by_cases hz : z ∈ Ez
      · rw [show ext w z = w z.toNat from ite_eq_left hz]
        rw [ee] at hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        rw [Int.toNat_natCast]
        exact (hw.1 x hx).1
      · exact le_of_eq (ite_eq_right hz).symm
    have hoff : ∀ z ∉ RG3.zs E, ext w z = 0 := by
      rw [← ee]
      exact fun _ hz => ite_eq_right hz
    have hpos : ∃ z, 0 < ext w z := by
      obtain ⟨x,hx,hx'⟩ := hw1
      exact ⟨x,by simpa [ext,ee,RG3.zs,hx] using hx'⟩
    have hev' (z : ℤ) : GQ1.extW E w z = ext w z := by
      simp [GQ1.extW,ext,ee,RG3.zs,eq_comm]
    by_cases no : X.card = 1
    · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp no
      exact Or.inl (RG3.oneRep hp hb hs heq hw.2 hev' hoff hv hve)
    obtain ⟨R,a,t,ha,hW,c,hc',he⟩ :=
      RG3.classify no hP ⟨_,hx⟩ hc hnn hoff hpos hv hve
    exact Or.inr ⟨R,a,t,ha,RG3.center hb hs heq hw.2 ha hc' (fun z => (hev' z).trans (he z)),
      hW,c,hc',he⟩
  by_cases ht : ∃ t, RG3.full (RG3.zs P) (RG3.zs E) t
  · left
    rw [ep,ee]
    refine RG3.common (s := s) hP (RG3.countFull hL hpb h8' hpz) active ext ?_
    obtain ⟨t,ht⟩ := ht
    intro w hw
    rcases dich w hw with hrep|⟨R,a,t',ha,_⟩
    · exact hrep
    exact False.elim (RG3.separate hL hL' hpb h22 hpz ht ha)
  right
  rw [ep,ee]
  refine RG3.choosePairs (s := s) hL hpb h3' h2' hpz active ext hex ?_
  intro w hw
  refine (dich w hw).resolve_left ?_
  rintro ⟨T,hT,u,_,hrep⟩
  obtain ⟨x,hx,hpos⟩ := hw.2.1
  have h1 : 0 < ext w x := by simpa [ext,ee,RG3.zs,hx] using hpos
  have hemt : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun ⟨j,hj⟩ =>
    ht ⟨j,(hT _ hj).2⟩
  rw [hrep,hemt,GR02.cv,Finset.sum_empty] at h1
  exact lt_irrefl _ h1
