import Conjectures.TriangleLogSaving.Gr07.Board
import Conjectures.TriangleLogSaving.Gc07

-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
/- Adapted from our GL05 Ban. Uses tiphereth-a's Gc07 uniform sieve,
building on kamyururi's Gf05. -/
open Finset Filter Real
open scoped Classical
namespace OrbitH

def hit (v : V) (i : Fin 4) : Finset ℤ := (gain v.k i).image fun j => j*R v
def apt (N : ℕ) (v : V) (i : Fin 4) (x : ℕ) : Prop :=
  center N v x ∧ ∀ d ∈ hit v i, ((x:ℤ)+d).toNat.Prime
def exactRow (v : V) (i : Fin 4) (x : ℕ) : Prop :=
  ∀ d ∈ arms v, ((x:ℤ)+d).toNat.Prime ↔ ∃ j ∈ gain v.k i, d = j*R v

open DualSieve319

private def back (v : V) := (wings v).image fun b => b-H v
private def baseA (v : V) := rest v ∪ back v
private def baseB (v : V) (i : Fin 4) := ports v ∪ back v ∪ hit v i

private theorem armCount {N : ℕ} {v : V} (g : RangeData N v) : (arms v).card = 8 := by
  have hk := g.kp
  have inj : Function.Injective (D v) := by
    intro i j h
    have e := mul_left_injective₀ g.ds.ne' (show ds v.k i * R v = ds v.k j * R v from h)
    fin_cases i <;> fin_cases j <;> simp [ds] at e ⊢ <;> omega
  have pos (i : Fin 4) : 0 < D v i := by
    apply mul_pos _ g.ds
    fin_cases i <;> simp [ds]
  unfold arms
  rw [card_union_of_disjoint, card_image_of_injective _ inj,
    card_image_of_injective _ (show Function.Injective (fun i => -D v i) from neg_injective.comp inj)]
  · simp
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,he⟩ := mem_image.mp hy
    have := pos i
    have := pos j
    omega

private theorem hits (v : V) (i : Fin 4) :
    hit v i ⊆ arms v ∧ (hit v i).card = 1 := by
  simp only [hit,gain,image_singleton,card_singleton,and_true,singleton_subset_iff]
  exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

private theorem scaleR {N : ℕ} {v : V} (g : RangeData N v) : R v ≤ (v.k:ℤ)*R v := by
  simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ v.k by have := g.kp; omega) g.ds.le

private theorem farArm {N : ℕ} {v : V} (g : RangeData N v) {a : ℤ} (ha : a ∈ arms v) :
    -5000*((v.k:ℤ)*R v) ≤ a ∧ a ≤ 5000*((v.k:ℤ)*R v) := by
  have bd (i : Fin 4) : 0 ≤ D v i ∧ D v i ≤ 5000*((v.k:ℤ)*R v) := by
    have hk := g.kp
    rw [D, ← mul_assoc]
    constructor
    · apply mul_nonneg _ g.ds.le
      fin_cases i <;> simp [ds] <;> omega
    apply mul_le_mul_of_nonneg_right _ g.ds.le
    fin_cases i <;> simp [ds] <;> omega
  rcases mem_union.mp ha with h|h <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h <;>
    have := bd i <;> omega

private theorem farRest {N : ℕ} {v : V} (g : RangeData N v) {a : ℤ} (ha : a ∈ rest v) :
    -(2*S v) ≤ a ∧ a ≤ 2*S v := by
  have hr := g.ds
  have hk := scaleR g
  rcases mem_union.mp ha with h|h
  · have := farArm g h
    unfold S
    omega
  simp only [ports, mem_insert, mem_singleton, S, B] at h
  unfold S
  omega

private theorem farBack {N : ℕ} {v : V} (g : RangeData N v) {a : ℤ} (ha : a ∈ back v) :
    -S v-H v ≤ a ∧ a ≤ S v-H v := by
  have hr := g.ds
  have hk := scaleR g
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  simp only [wings,mem_insert,mem_singleton,B] at hj
  unfold S
  omega

private theorem counts {N : ℕ} {v : V} (g : RangeData N v) (i : Fin 4) :
    (baseA v).card = 14 ∧ (baseB v i).card = 7 ∧ baseB v i ⊆ baseA v ∧
    Disjoint (arms v) (ports v ∪ back v) ∧ ∀ a ∈ baseA v, |a| ≤ 2*(N:ℤ) := by
  have hr := g.ds
  have hk := scaleR g
  have hs := g.ss
  have hh := g.hh
  have dp : Disjoint (arms v) (ports v) := by
    apply disjoint_left.mpr
    intro a h k
    have := farArm g h
    simp only [ports,mem_insert,mem_singleton,S,B] at k
    omega
  have db : Disjoint (rest v) (back v) := by
    apply disjoint_left.mpr
    intro a h k
    have := farRest g h
    have := farBack g k
    omega
  have pc : (ports v).card = 4 := by
    unfold ports S B
    repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
    rfl
  have bc : (back v).card = 2 := by
    rw [back, card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)]
    unfold wings B
    rw [card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  have da : Disjoint (arms v) (ports v ∪ back v) :=
    disjoint_union_right.mpr ⟨dp,db.mono_left subset_union_left⟩
  refine ⟨?_,?_,?_,da,?_⟩
  · rw [baseA, card_union_of_disjoint db, rest, card_union_of_disjoint dp,armCount g,pc,bc]
  · rw [baseB, card_union_of_disjoint (da.symm.mono_right (hits v i).1),
      card_union_of_disjoint (db.mono_left subset_union_right),pc,bc,(hits v i).2]
  · exact union_subset (union_subset_union subset_union_right (Subset.refl _))
      ((hits v i).1.trans (subset_union_left.trans subset_union_left))
  · intro a ha
    rw [abs_le]
    rcases mem_union.mp ha with h|h
    · have := farRest g h
      omega
    have := farBack g h
    omega

private theorem weakPos {N : ℕ} {v : V} (g : RangeData N v) {z : ℤ} (hz : 0 < z)
    (h : √(log (((H v+S v).toNat:ℕ):ℝ)) < log z.toNat.minFac) : weak N z := by
  unfold weak
  rw [show z.natAbs = z.toNat by omega]
  have hl : N ≤ (H v+S v).toNat := by have := g.hh; have := g.ss; omega
  exact lt_of_le_of_lt (sqrt_le_sqrt (Real.log_le_log
    (by exact_mod_cast (show 0 < N by have := g.big; omega)) (by exact_mod_cast hl))) h

private theorem strongPos {N : ℕ} {z : ℤ} (h : (N:ℤ) ≤ 4*z) (hp : z.toNat.Prime) :
    strong N z := by
  unfold strong
  rw [show z.natAbs = z.toNat by omega]
  exact ⟨hp, by omega⟩

private theorem row {N x : ℕ} {v : V} {i : Fin 4} (g : RangeData N v) (hx : apt N v i x) :
    x ≤ N ∧ (∀ a ∈ baseA v, strong N ((x:ℤ)+a) ∨ weak N ((x:ℤ)+a)) ∧
    (∀ a ∈ baseB v i, strong N ((x:ℤ)+a)) := by
  obtain ⟨⟨⟨hl,hu⟩,hw,hp,ha⟩,ht⟩ := hx
  have hh := g.hh
  have hs := g.ss
  have h : ∀ a ∈ baseB v i, strong N ((x:ℤ)+a) := by
    intro a h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · have := farRest g (mem_union_right (arms v) h)
        exact strongPos (by omega) (hp a h)
      have := farBack g h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      unfold strong
      rw [show ((x:ℤ)+(b-H v)).natAbs = (H v-(x+b)).toNat by omega]
      exact ⟨(hw b hb).1,by omega⟩
    have := farRest g (mem_union_left (ports v) ((hits v i).1 h))
    exact strongPos (by omega) (ht a h)
  refine ⟨by omega,?_,h⟩
  intro a h'
  rcases mem_union.mp h' with k|k
  · have := farRest g k
    rcases mem_union.mp k with k|k
    · exact Or.inr (weakPos g (by omega) (ha a k).2)
    exact Or.inl (h a (mem_union_left _ (mem_union_left _ k)))
  exact Or.inl (h a (mem_union_left _ (mem_union_right _ k)))

private theorem shrink {N : ℕ} {c : ℝ} (hc : 0 < c)
    (hl : 0 < log N) (hg : 30/c < log N ^ (1/4:ℝ)) {T U : Finset ℕ}
    (hsize : c*N ≤ T.card * (log N)^7 * (√(log N))^7)
    (h : (U.card:ℝ) * log N ^ (43/4:ℝ) ≤ N) : 30 * U.card < T.card := by
  have he : log N ^ (43/4:ℝ) = log N ^ 7 * (√(log N))^7 * log N ^ (1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hl.le, ← Real.rpow_natCast (log N) 7, ← Real.rpow_add hl, ← Real.rpow_add hl]
    norm_num
  rw [he, ← mul_assoc, ← mul_assoc] at h
  have hn : 0 < (N:ℝ) := by
    by_cases hN : N = 0
    · simp [hN] at hl
    positivity
  have e := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hg) hn
  have e' := mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hl.le (1/4))
  have hh : (30:ℝ)*U.card * ((log N)^7 * (√(log N))^7 * log N ^ (1/4:ℝ)) <
      T.card * ((log N)^7 * (√(log N))^7 * log N ^ (1/4:ℝ)) := by
    linarith only [e,e',h]
  exact_mod_cast (lt_of_mul_lt_mul_right hh (by positivity))

theorem ban (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ (v : V) (i : Fin 4) (T : Finset ℕ), RangeData N v →
    (∀ x ∈ T, apt N v i x) → c*N ≤ T.card * (log N)^7 * (√(log N))^7 →
    2*(T.filter (exactRow v i)).card ≥ T.card ∧
    ∀ b : ℤ, (∀ x ∈ T, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H v+S v ∧
     Real.sqrt (Real.log (((H v + S v).toNat:ℕ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest v := by
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp hl
  filter_upwards [DualSieve319.uniform 7 8 (by decide) (1/4) (by norm_num),
    DualSieve319.uniform 8 6 (by decide) (1/4) (by norm_num),
    ht.eventually (eventually_gt_atTop (30/c)), hl.eventually (eventually_gt_atTop 0)]
    with N hU hV hg hL
  intro v i T g hT hsize
  have hh := g.hh
  have hs := g.ss
  obtain ⟨ca,cb,sub,dis,bound⟩ := counts g i
  have sm := fun {U : Finset ℕ} => @shrink N c hc hL hg T U hsize
  constructor
  · let bad (d : ℤ) := T.filter fun (x : ℕ) => d ∉ hit v i ∧ ((x:ℤ)+d).toNat.Prime
    have small : ∀ d ∈ arms v, 30 * (bad d).card ≤ T.card := by
      intro d hd
      by_cases hd' : d ∈ hit v i
      · simp [bad,hd']
      have nd : d ∉ baseB v i := fun h =>
        (mem_union.mp h).elim (disjoint_left.mp dis hd) hd'
      have hdA : d ∈ baseA v := mem_union_left _ (mem_union_left _ hd)
      refine le_of_lt (sm ?_)
      have h := hV (baseA v) (insert d (baseB v i)) (insert_subset hdA sub)
        ca (by rw [card_insert_of_notMem nd, cb]) bound (bad d) (by
          intro x hx
          obtain ⟨hxt,_,hp⟩ := mem_filter.mp hx
          obtain ⟨h1,h2,h3⟩ := row g (hT x hxt)
          refine ⟨h1,h2,?_⟩
          intro a ha
          rcases mem_insert.mp ha with rfl|ha
          · have := farRest g (mem_union_left (ports v) hd)
            have := (hT x hxt).1.1
            exact strongPos (by omega) hp
          exact h3 a ha)
      norm_num at h
      convert h using 3
    have cover : T ⊆ T.filter (exactRow v i) ∪ (arms v).biUnion bad := by
      intro x hx
      by_cases ex : exactRow v i x
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,ex⟩)
      apply mem_union_right
      by_contra hn
      apply ex
      intro d hd
      constructor
      · intro hp
        have hh' : d ∈ hit v i := by
          by_contra he
          exact hn (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hx,he,hp⟩⟩)
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hh'
        exact ⟨j,hj,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        exact (hT x hx).2 _ (mem_image.mpr ⟨j,hj,rfl⟩)
    have h1 := (card_le_card cover).trans (card_union_le _ _)
    have h2 : 30 * ((arms v).biUnion bad).card ≤ 8 * T.card := by
      refine (Nat.mul_le_mul_left 30 card_biUnion_le).trans ?_
      rw [mul_sum]
      simpa only [sum_const,smul_eq_mul,armCount g] using sum_le_sum small
    omega
  · intro b hb
    by_contra hbr
    have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := g.big; omega)
    obtain ⟨p,hp⟩ : T.Nonempty := by
      by_contra! he
      rw [he] at hsize
      simp at hsize
      exact (not_le.mpr (mul_pos hc hN)) hsize
    have hpx := (hT p hp).1.1
    obtain ⟨hl',hu',_⟩ := hb p hp
    have nd : b ∉ baseA v := by
      intro h
      have := farBack g ((mem_union.mp h).resolve_left hbr)
      omega
    have h := hU (insert b (baseA v)) (baseB v i) (sub.trans (subset_insert _ _))
      (by rw [card_insert_of_notMem nd,ca]) cb (by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · rw [abs_le]; omega
        exact bound a ha) T (by
        intro x hx
        obtain ⟨h1,h2,h3⟩ := row g (hT x hx)
        refine ⟨h1,?_,h3⟩
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact Or.inr (weakPos g (hb x hx).1 (hb x hx).2.2)
        exact h2 a ha)
    have h' : 30*T.card < T.card := sm (by convert h using 3; norm_num)
    omega

end OrbitH
