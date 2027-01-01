import Conjectures.TriangleLogSaving.Gc06.Arena
import Conjectures.TriangleLogSaving.Gc06.Seed
import Conjectures.TriangleLogSaving.Gc07

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
/- Adapted from our GL05 Ban. Uses tiphereth-a's Gc07 uniform sieve,
building on kamyururi's Gf05. -/
open Finset Filter Real
open scoped Classical
namespace TileC

open DualSieve319

theorem armCount {k : ℕ} {s : Ix k → ℤ} (hs : UnitS s) : (allF s).card = 8*2^k := by
  unfold allF
  rw [card_biUnion]
  · simp [full_card hs,pow_succ]
    ring
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨ε,rfl⟩ := full_iff.mp hi
  obtain ⟨η,he⟩ := full_iff.mp hj
  exact hij (tip_eq hs he).1

variable {k N : ℕ} {s : Ix k → ℤ} {S H : ℤ}

private def back (s : Ix k → ℤ) (H : ℤ) := (seed s).image fun b => b-H
private def baseA (s : Ix k → ℤ) (S H : ℤ) := rest s S ∪ back s H
private def baseB (s : Ix k → ℤ) (S H : ℤ) := ports s S ∪ back s H ∪ full s 3

private lemma smallSeed (g : RangeData N s S H) {b : ℤ} (hb : b ∈ seed s) :
    -S ≤ 10*b ∧ 10*b ≤ S := by
  apply abs_le.mp
  rw [abs_mul,show |(10:ℤ)| = 10 by decide]
  exact g.tiny _ (mem_union_right _ (mem_union_left _ hb))

private lemma farArm (g : RangeData N s S H) {a : ℤ} (ha : a ∈ allF s) :
    -S ≤ 10*a ∧ 10*a ≤ S := by
  apply abs_le.mp
  rw [abs_mul,show |(10:ℤ)| = 10 by decide]
  exact g.tiny _ (mem_union_right _ (mem_union_right _ ha))

private lemma farRest (g : RangeData N s S H) {a : ℤ} (ha : a ∈ rest s S) :
    -(2*S) ≤ a ∧ a ≤ 2*S := by
  have := g.ss
  rcases mem_union.mp ha with h|h
  · have := farArm g h
    omega
  rcases mem_union.mp h with h|h <;> obtain ⟨b,hb,rfl⟩ := mem_image.mp h <;>
    have := smallSeed g hb <;> omega

private lemma farBack (g : RangeData N s S H) {a : ℤ} (ha : a ∈ back s H) :
    -S-H ≤ a ∧ a ≤ S-H := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have := smallSeed g hb
  omega

private lemma hits (s : Ix k → ℤ) : full s 3 ⊆ allF s :=
  subset_biUnion_of_mem _ (mem_univ _)

private lemma counts (g : RangeData N s S H) :
    (baseA s S H).card = 11*2^k ∧ (baseB s S H).card = 5*2^k ∧
    baseB s S H ⊆ baseA s S H ∧ Disjoint (allF s) (ports s S ∪ back s H) ∧
    ∀ a ∈ baseA s S H, |a| ≤ 2*(N:ℤ) := by
  have hs := g.ss
  have hh := g.hh
  have dp : Disjoint (allF s) (ports s S) := by
    apply disjoint_left.mpr
    intro a h k
    have := farArm g h
    rcases mem_union.mp k with k|k <;> obtain ⟨b,hb,rfl⟩ := mem_image.mp k <;>
      have := smallSeed g hb <;> omega
  have db : Disjoint (rest s S) (back s H) := by
    apply disjoint_left.mpr
    intro a h k
    have := farRest g h
    have := farBack g k
    omega
  have pc : (ports s S).card = 2*2^k := by
    rw [ports,card_union_of_disjoint,card_image_of_injective _ (add_left_injective S),
      card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h),seedCard g.unit]
    · omega
    apply disjoint_left.mpr
    intro a h k
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨d,hd,e⟩ := mem_image.mp k
    have := smallSeed g hb
    have := smallSeed g hd
    omega
  have bc : (back s H).card = 2^k := by
    rw [back,card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h),seedCard g.unit]
  have da : Disjoint (allF s) (ports s S ∪ back s H) :=
    disjoint_union_right.mpr ⟨dp,db.mono_left subset_union_left⟩
  refine ⟨?_,?_,?_,da,?_⟩
  · rw [baseA,card_union_of_disjoint db,rest,card_union_of_disjoint dp,armCount g.unit,pc,bc]
    omega
  · rw [baseB,card_union_of_disjoint (da.symm.mono_right (hits s)),
      card_union_of_disjoint (db.mono_left subset_union_right),pc,bc,full_card g.unit,pow_succ]
    omega
  · exact union_subset (union_subset_union subset_union_right (Subset.refl _))
      ((hits s).trans (subset_union_left.trans subset_union_left))
  · intro a ha
    rw [abs_le]
    rcases mem_union.mp ha with h|h
    · have := farRest g h
      omega
    have := farBack g h
    omega

private theorem weakPos (g : RangeData N s S H) {z : ℤ} (hz : 0 < z)
    (h : √(log (((H+S).toNat:ℕ):ℝ)) < log z.toNat.minFac) : weak N z := by
  unfold weak
  rw [show z.natAbs = z.toNat by omega]
  have hl : N ≤ (H+S).toNat := by have := g.hh; have := g.ss; omega
  exact lt_of_le_of_lt (sqrt_le_sqrt (Real.log_le_log
    (by exact_mod_cast (show 0 < N by have := g.big; omega)) (by exact_mod_cast hl))) h

private theorem strongPos {N : ℕ} {z : ℤ} (h : (N:ℤ) ≤ 4*z) (hp : z.toNat.Prime) :
    strong N z := by
  unfold strong
  rw [show z.natAbs = z.toNat by omega]
  exact ⟨hp, by omega⟩

private lemma row (g : RangeData N s S H) {x : ℤ}
    (hx : center N s S H x) (ht : ∀ d ∈ full s 3, (x+d).toNat.Prime) :
    (0 ≤ x ∧ x ≤ N) ∧ (∀ a ∈ baseA s S H, strong N (x+a) ∨ weak N (x+a)) ∧
    (∀ a ∈ baseB s S H, strong N (x+a)) := by
  obtain ⟨⟨hl,hu⟩,hw,hp,ha⟩ := hx
  have hh := g.hh
  have hs := g.ss
  have h : ∀ a ∈ baseB s S H, strong N (x+a) := by
    intro a h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · have := farRest g (mem_union_right (allF s) h)
        exact strongPos (by omega) (hp a h)
      have := farBack g h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      unfold strong
      rw [show (x+(b-H)).natAbs = (H-(x+b)).toNat by omega]
      exact ⟨(hw b hb).1,by omega⟩
    have := farArm g (hits s h)
    exact strongPos (by omega) (ht a h)
  refine ⟨by omega,?_,h⟩
  intro a h'
  rcases mem_union.mp h' with e|e
  · have := farRest g e
    rcases mem_union.mp e with e|e
    · exact Or.inr (weakPos g (by omega) (ha a e).2)
    exact Or.inl (h a (mem_union_left _ (mem_union_left _ e)))
  exact Or.inl (h a (mem_union_left _ (mem_union_right _ e)))

private theorem shrink (p q a b K : ℕ) (hp : 0 < p)
    (hrel : 2*p+q = 2*a+b+1) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ (A B : Finset ℤ), B ⊆ A → A.card = p+q → B.card = p →
      (∀ d ∈ A, |d| ≤ 2*(N:ℤ)) → ∀ (T U : Finset ℤ),
      c*N ≤ T.card * (log N)^a * (√(log N))^b →
      (∀ x ∈ U, (0 ≤ x ∧ x ≤ N) ∧ (∀ d ∈ A, strong N (x+d) ∨ weak N (x+d)) ∧
        (∀ d ∈ B, strong N (x+d))) → K*U.card < T.card := by
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp hl
  filter_upwards [DualSieve319.uniform p q hp (1/4) (by norm_num),
    ht.eventually (eventually_gt_atTop (K/c)), hl.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N hU hg hL hN
  intro A B sub ca cb bound T U hsize hrow
  have h := hU A B sub ca cb bound (U.image Int.toNat) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨hy0,hyN⟩,e,f⟩ := hrow y hy
    rw [Int.toNat_of_nonneg hy0]
    exact ⟨by omega,e,f⟩)
  have hi : Set.InjOn Int.toNat U := by
    intro x hx y hy he
    have := (hrow x hx).1
    have := (hrow y hy).1
    omega
  have he : log N ^ ((p:ℝ)+q/2-1/4) = log N ^ a * (√(log N))^b * log N ^ (1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast (log N) a,
      ← Real.rpow_add hL, ← Real.rpow_add hL]
    congr 1
    have eq : 2*(p:ℝ)+q = 2*(a:ℝ)+b+1 := by exact_mod_cast hrel
    linarith
  rw [card_image_of_injOn hi, he] at h
  have e := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hg) (show (0:ℝ) < N by positivity)
  have e' := mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hL.le (1/4))
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) K)
  change (K:ℝ)*N < log N ^ (1/4:ℝ)*c*N at e
  have hh : (K:ℝ)*U.card * ((log N)^a * (√(log N))^b * log N ^ (1/4:ℝ)) <
      T.card * ((log N)^a * (√(log N))^b * log N ^ (1/4:ℝ)) := by
    linarith only [e,e',h']
  exact_mod_cast (lt_of_mul_lt_mul_right hh (by positivity))

theorem ban (k : ℕ) (hK : 0 < k) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ (s : Ix k → ℤ) (S H : ℤ), RangeData N s S H →
    (∀ T : Finset ℤ, (∀ x ∈ T, center N s S H x ∧ ∀ d ∈ full s 3, (x+d).toNat.Prime) →
      c*N ≤ T.card * (log N)^(5*2^k) * (√(log N))^(6*2^k) →
      2*(T.filter fun x => ∀ d ∈ allF s, (x+d).toNat.Prime → d ∈ full s 3).card ≥ T.card) ∧
    (∀ T : Finset ℤ, (∀ x ∈ T, center N s S H x ∧ ∀ d ∈ allF s, (x+d).toNat.Prime) →
      c*N ≤ T.card * (log N)^(11*2^k) →
      ∀ b : ℤ, (∀ x ∈ T, passes H S (x+b)) → b ∈ rest s S) := by
  have hk : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) hK.ne'
  filter_upwards [shrink (5*2^k+1) (6*2^k-1) (5*2^k) (6*2^k) (2*(8*2^k))
      (by omega) (by omega) c hc,
    shrink (11*2^k) 1 (11*2^k) 0 1 (by omega) (by omega) c hc] with N hU hV
  intro s S H g
  have hh := g.hh
  have hs := g.ss
  obtain ⟨ca,cb,sub,dis,bound⟩ := counts g
  constructor
  · intro T hT hsize
    let bad (d : ℤ) := T.filter fun x => d ∉ full s 3 ∧ (x+d).toNat.Prime
    have small : ∀ d ∈ allF s, 2*(8*2^k) * (bad d).card ≤ T.card := by
      intro d hd
      by_cases hd' : d ∈ full s 3
      · simp [bad,hd']
      have nd : d ∉ baseB s S H := fun h =>
        (mem_union.mp h).elim (disjoint_left.mp dis hd) hd'
      have hdA : d ∈ baseA s S H := mem_union_left _ (mem_union_left _ hd)
      refine le_of_lt (hU (baseA s S H) (insert d (baseB s S H)) (insert_subset hdA sub)
        (by omega) (by rw [card_insert_of_notMem nd,cb]) bound T (bad d) hsize ?_)
      intro x hx
      obtain ⟨hxt,_,hp⟩ := mem_filter.mp hx
      obtain ⟨h1,h2,h3⟩ := row g (hT x hxt).1 (hT x hxt).2
      refine ⟨h1,h2,?_⟩
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · have := farArm g hd
        have := (hT x hxt).1.1
        exact strongPos (by omega) hp
      exact h3 a ha
    let good := fun x : ℤ => ∀ d ∈ allF s, (x+d).toNat.Prime → d ∈ full s 3
    have cover : T ⊆ T.filter good ∪ (allF s).biUnion bad := by
      intro x hx
      by_cases ex : good x
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,ex⟩)
      apply mem_union_right
      by_contra hn
      apply ex
      intro d hd hp
      by_contra he
      exact hn (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hx,he,hp⟩⟩)
    have h1 := (card_le_card cover).trans (card_union_le _ _)
    have h2 : 2*(8*2^k) * ((allF s).biUnion bad).card ≤ 8*2^k * T.card := by
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum]
      simpa only [sum_const,smul_eq_mul,armCount g.unit] using sum_le_sum small
    rw [mul_comm 2, mul_assoc] at h2
    have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
    change 2*(T.filter good).card ≥ T.card
    omega
  · intro T hT hsize b hb
    by_contra hbr
    have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := g.big; omega)
    obtain ⟨p,hp⟩ : T.Nonempty := by
      by_contra! he
      rw [he] at hsize
      simp at hsize
      exact (not_le.mpr (mul_pos hc hN)) hsize
    have hpx := (hT p hp).1.1
    obtain ⟨hl',hu',_⟩ := hb p hp
    have nd : b ∉ baseA s S H := by
      intro h
      have := farBack g ((mem_union.mp h).resolve_left hbr)
      omega
    have h := hV (insert b (baseA s S H)) (baseA s S H) (subset_insert _ _)
      (by rw [card_insert_of_notMem nd,ca]) ca (by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · rw [abs_le]; omega
        exact bound a ha) T T (by simpa using hsize) (by
        intro x hx
        obtain ⟨h1,h2,h3⟩ := row g (hT x hx).1 (fun d hd => (hT x hx).2 d (hits s hd))
        refine ⟨h1,?_,?_⟩
        · intro a ha
          rcases mem_insert.mp ha with rfl|ha
          · exact Or.inr (weakPos g (hb x hx).1 (hb x hx).2.2)
          exact h2 a ha
        intro a ha
        rcases mem_union.mp ha with e|e
        · rcases mem_union.mp e with e|e
          · have := farArm g e
            have := (hT x hx).1.1
            exact strongPos (by omega) ((hT x hx).2 a e)
          exact h3 a (mem_union_left _ (mem_union_left _ e))
        exact h3 a (mem_union_left _ (mem_union_right _ e)))
    omega

end TileC
