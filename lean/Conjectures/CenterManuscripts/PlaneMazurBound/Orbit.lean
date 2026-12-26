import Conjectures.CenterManuscripts.PlaneMazurBound.Coordinates

/- The differences of x coordinates on a prime orbit have a common
   primitive integral scaling. We derive their local progression from
   the chord identity and a finite dimensional linear equation.
   The ordering of the labels depends on the prime. Determinants and a
   sum over triples allow us to compare all primes in one calculation.
   The final height estimate is kept separate from this argument. -/

namespace WardMin

variable {n : ℕ}

def Valid (i j : ZMod n) : Prop := i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ i ≠ -j

lemma Valid.rev {i j : ZMod n} (h : Valid i j) : Valid j i :=
  ⟨h.2.1,h.1,Ne.symm h.2.2.1,fun eq => h.2.2.2 (by rw [eq, neg_neg])⟩

lemma Valid.negL {i j : ZMod n} (h : Valid i j) : Valid (-i) j :=
  ⟨neg_ne_zero.mpr h.1,h.2.1,fun eq => h.2.2.2 (by rw [← eq,neg_neg]),
    fun eq => h.2.2.1 (neg_injective eq)⟩

lemma Valid.sm {i j : ZMod n} (h : Valid i j) : i + j ≠ 0 :=
  fun eq => h.2.2.2 (add_eq_zero_iff_eq_neg.mp eq)

lemma Valid.df {i j : ZMod n} (h : Valid i j) : i - j ≠ 0 :=
  sub_ne_zero.mpr h.2.2.1

structure Spectrum (n : ℕ) where
  L : ZMod n → ℚ
  g : ZMod n → ZMod n → ℚ
  evenL : ∀ i, L (-i) = L i
  eqn : ∀ i j, Valid i j → g i j = L (i+j) + L (i-j) - 2*L i - 2*L j
  pos : ∀ i j, Valid i j → 0 ≤ g i j
  zero : ∃ i j, Valid i j ∧ g i j = 0
  tri : ∀ i j k, Valid i j → Valid j k → Valid i k → min (g i j) (g j k) ≤ g i k

namespace Spectrum

variable (s : Spectrum n) {i j u : ZMod n}

lemma flip (h : Valid i j) : s.g i j = s.g j i := by
  rw [s.eqn _ _ h, s.eqn _ _ h.rev, add_comm j i, ← neg_sub i j, s.evenL]
  ring

lemma neg_left (h : Valid i j) : s.g (-i) j = s.g i j := by
  rw [s.eqn _ _ h.negL, s.eqn _ _ h, show -i + j = -(i-j) by ring,
    show -i - j = -(i+j) by ring, s.evenL, s.evenL, s.evenL]
  ring

lemma zero_near (hi : i ≠ 0) : ∃ j, Valid i j ∧ s.g i j = 0 := by
  obtain ⟨a,b,hab,eq⟩ := s.zero
  by_cases ha : i = a
  · subst i
    exact ⟨b, hab, eq⟩
  by_cases hna : i = -a
  · subst i
    exact ⟨b, hab.negL, (s.neg_left hab).trans eq⟩
  by_cases hb : i = b
  · subst i
    exact ⟨a, hab.rev, (s.flip hab.rev).trans eq⟩
  by_cases hnb : i = -b
  · subst i
    exact ⟨a, hab.rev.negL, (s.neg_left hab.rev).trans ((s.flip hab.rev).trans eq)⟩
  have ia : Valid i a := ⟨hi,hab.1,ha,hna⟩
  have ib : Valid i b := ⟨hi,hab.2.1,hb,hnb⟩
  have ht := s.tri _ _ _ ia.rev ib hab
  rw [eq, s.flip ia.rev, min_le_iff] at ht
  rcases ht with h | h
  · exact ⟨a, ia, le_antisymm h (s.pos _ _ ia)⟩
  · exact ⟨b, ib, le_antisymm h (s.pos _ _ ib)⟩

variable [Fact n.Prime]

lemma nonnegative_endpoint (h : Valid i j) (hz : s.g i j = 0) :
    0 ≤ s.L i ∨ 0 ≤ s.L j := by
  let S := Finset.univ.erase (0 : ZMod n)
  have mem : ∀ v, v ∈ S ↔ v ≠ 0 := by simp [S]
  obtain ⟨v, hv0, hlow⟩ := S.exists_min_image s.L ⟨i,(mem i).mpr h.1⟩
  have low (a : ZMod n) (ha : a ≠ 0) := hlow a ((mem a).mpr ha)
  have v0 := (mem v).mp hv0
  have aux (a b : ZMod n) (ab : Valid a b) (av : s.L a = s.L v)
      (eq : s.g a b ≤ 0) : 0 ≤ s.L b := by
    rw [s.eqn _ _ ab] at eq
    linarith only [av,eq,low _ ab.sm,low _ ab.df]
  by_cases iv : i = v
  · exact Or.inr (aux i j h (congrArg _ iv) hz.le)
  by_cases inv : i = -v
  · exact Or.inr (aux i j h (by rw [inv,s.evenL]) hz.le)
  by_cases jv : j = v
  · exact Or.inl (aux j i h.rev (congrArg _ jv) (by rw [s.flip h.rev, hz]))
  by_cases jnv : j = -v
  · exact Or.inl (aux j i h.rev (by rw [jnv,s.evenL]) (by rw [s.flip h.rev, hz]))
  have hi : Valid i v := ⟨h.1,v0,iv,inv⟩
  have hj : Valid j v := ⟨h.2.1,v0,jv,jnv⟩
  have ht := s.tri _ _ _ hi hj.rev h
  rw [hz, s.flip hi, min_le_iff] at ht
  exact ht.imp (aux v i hi.rev rfl) (aux v j hj.rev rfl)

lemma maximizer : ∃ u, u ≠ 0 ∧ 0 ≤ s.L u ∧ ∀ i, i ≠ 0 → s.L i ≤ s.L u := by
  let S := Finset.univ.erase (0 : ZMod n)
  have mem : ∀ v, v ∈ S ↔ v ≠ 0 := by simp [S]
  obtain ⟨i,j,h,hz⟩ := s.zero
  obtain ⟨u,h0,hh⟩ := S.exists_max_image s.L ⟨i,(mem i).mpr h.1⟩
  have hi (a : ZMod n) (ha : a ≠ 0) := hh a ((mem a).mpr ha)
  refine ⟨u,(mem u).mp h0,?_,hi⟩
  exact (s.nonnegative_endpoint h hz).elim (fun t => t.trans (hi _ h.1))
    (fun t => t.trans (hi _ h.2.1))

lemma smul_ne {u : ZMod n} (hu : u ≠ 0) {a : ℕ} (ha : 1 ≤ a) (han : a < n) :
    a • u ≠ 0 := by
  rw [nsmul_eq_mul]
  exact mul_ne_zero (fun h => (Nat.not_le.mpr han)
    (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h))) hu

lemma pair {a b : ℕ} (hu : u ≠ 0) (ha : 1 ≤ a) (hb : a < b)
    (hab : a + b < n) : Valid (a • u) (b • u) := by
  refine ⟨smul_ne hu ha (by omega), smul_ne hu (by omega) (by omega), ?_, ?_⟩
  · intro h
    have e := congrArg (ZMod.val (n := n)) (mul_right_cancel₀ hu
      (show (a : ZMod n) * u = (b : ZMod n) * u by simpa only [nsmul_eq_mul] using h))
    rw [ZMod.val_natCast_of_lt (by omega : a < n),
      ZMod.val_natCast_of_lt (by omega : b < n)] at e
    omega
  · intro h
    apply smul_ne hu (by omega : 1 ≤ a + b) hab
    rw [add_smul,h,neg_add_cancel]

lemma twice {v : ZMod n} (hn : 5 ≤ n) (hv : v ≠ 0) : v+v ≠ 0 := by
  simpa only [two_smul] using smul_ne hv (by decide : 1 ≤ 2) (by omega : 2 < n)

lemma max_le (hu : ∀ x, x ≠ 0 → s.L x ≤ s.L u) (h : Valid i u) : s.L i ≤ 0 := by
  have hg := s.pos _ _ h
  rw [s.eqn _ _ h] at hg
  linarith only [hg, hu _ h.sm, hu _ h.df]

lemma second_max (hn : 5 ≤ n) (hu : ∀ x, x ≠ 0 → s.L x ≤ s.L u)
    (h : Valid i u) (hi : 0 ≤ s.L i) : s.L u = 0 ∧ s.L (2 • u) = 0 := by
  have hg := s.pos _ _ h
  rw [s.eqn _ _ h] at hg
  have sm := hu _ h.sm
  have df := hu _ h.df
  have hs : s.L (i + u) = s.L u := by linarith only [hg,sm,df,hi]
  have hd : s.L (i - u) = s.L u := by linarith only [hg,sm,df,hi]
  have sep : Valid (i+u) (i-u) := by
    refine ⟨h.sm,h.df,?_,?_⟩
    · intro e
      apply twice hn h.2.1
      calc
        u + u = (i + u) - (i - u) := by ring
        _ = 0 := sub_eq_zero.mpr e
    · intro e
      apply twice hn h.1
      calc
        i + i = (i + u) + (i-u) := by ring
        _ = 0 := add_eq_zero_iff_eq_neg.mpr e
  have ha := s.pos _ _ sep
  rw [s.eqn _ _ sep,hs,hd] at ha
  have h2 : (i+u)-(i-u) = 2 • u := by rw [two_smul]; ring
  rw [← h2]
  constructor <;> linarith only [ha,hi,hu _ h.1,hu _ sep.sm,hu _ sep.df]

lemma order_cases (hn : 5 ≤ n) (hu : ∀ x, x ≠ 0 → s.L x ≤ s.L u) :
    (s.L u = 0 ∧ s.L (2 • u) = 0) ∨ ∀ i, Valid i u → s.g i u = 0 := by
  by_cases h : ∃ i, Valid i u ∧ 0 ≤ s.L i
  · obtain ⟨i, h, p⟩ := h
    exact Or.inl (s.second_max hn hu h p)
  right
  intro i hi
  obtain ⟨j, hj, eq⟩ := s.zero_near hi.1
  have hj0 := (s.nonnegative_endpoint hj eq).resolve_left fun e => h ⟨i,hi,e⟩
  by_cases e : j = u
  · exact e ▸ eq
  by_cases en : j = -u
  · subst j
    rwa [s.flip hj, s.neg_left hi.rev, s.flip hi.rev] at eq
  exact False.elim (h ⟨j, ⟨hj.2.1,hi.2.1,e,en⟩,hj0⟩)

lemma formula (hn : 5 ≤ n) (hu : u ≠ 0) (hm : ∀ x, x ≠ 0 → s.L x ≤ s.L u)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    s.L (k • u) = (k : ℚ)^2 * s.L u + ((k : ℚ) - 1) * (s.L (2 • u) - 4 * s.L u) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp
    | 2 => push_cast; ring
    | k+3 =>
      have h1 := ih (k+1) (by omega) (by omega) (by omega)
      have h2 := ih (k+2) (by omega) (by omega) (by omega)
      have hi : Valid ((k+2) • u) u := by
        simpa only [one_smul] using
          (pair hu (by decide : 1 ≤ 1) (by omega : 1 < k+2) (by omega : 1+(k+2) < n)).rev
      have he := s.eqn _ _ hi
      have hs : (k+2) • u + u = (k+3) • u := (succ_nsmul _ _).symm
      have hd : (k+2) • u - u = (k+1) • u := by
        rw [succ_nsmul, add_sub_cancel_right]
      rw [hs, hd, h1, h2] at he
      rcases s.order_cases hn hm with ⟨hM,hD⟩ | eq
      · have hb := hm _ (smul_ne hu (by omega : 1 ≤ k+3) hkn)
        have hp := s.pos _ _ hi
        rw [he,hM,hD] at hp
        rw [hM] at hb
        rw [hM,hD]
        linarith only [hb,hp]
      · rw [eq _ hi] at he
        push_cast at he ⊢
        linarith only [he]

end Spectrum

theorem classify {n : ℕ} [Fact n.Prime] (hn : 5 ≤ n) (L : ZMod n → ℚ)
    (g : ZMod n → ZMod n → ℚ) (hL : ∀ i, L (-i) = L i)
    (he : ∀ i j, Valid i j → g i j = L (i+j) + L (i-j) - 2*L i - 2*L j)
    (hp : ∀ i j, Valid i j → 0 ≤ g i j)
    (hz : ∃ i j, Valid i j ∧ g i j = 0)
    (ht : ∀ i j k, Valid i j → Valid j k → Valid i k → min (g i j) (g j k) ≤ g i k) :
    ∃ u : ZMod n, u ≠ 0 ∧ ∃ d : ℚ, 0 ≤ d ∧ ∀ i j : ℕ, 1 ≤ i → i < j → 2*j < n →
      g (i • u) (j • u) = ((i : ℚ) - 1) * d := by
  let s : Spectrum n := ⟨L,g,hL,he,hp,hz,ht⟩
  obtain ⟨u,hu,h0,hm⟩ := s.maximizer
  refine ⟨u, hu, -2 * (L (2 • u) - 4 * L u), ?_, ?_⟩
  · have h2 : L (2 • u) ≤ L u :=
      hm _ (Spectrum.smul_ne hu (by decide : 1 ≤ 2) (by omega : 2 < n))
    change 0 ≤ L u at h0
    linarith only [h0,h2]
  intro i j hi hij hj
  have h := Spectrum.pair hu hi hij (by omega)
  have heq : ∀ k : ℕ, 1 ≤ k → k < n →
      L (k • u) = (k : ℚ)^2 * L u + ((k : ℚ) - 1) * (L (2 • u) - 4 * L u) :=
    s.formula hn hu hm
  rw [he _ _ h, ← add_smul, ← neg_sub (j • u) (i • u), hL,
    sub_eq_add_neg (j • u) (i • u), ← sub_nsmul u hij.le,
    heq (i+j) (by omega) (by omega), heq (j-i) (by omega) (by omega),
    heq i hi (by omega), heq j (by omega) (by omega), Nat.cast_add,
    Nat.cast_sub hij.le]
  ring

end WardMin

namespace PlaneWard
open WardMin

theorem growth_zero {α : Type} [Fintype α] (f : α → α) (u : α → ℚ)
    (a : ℚ) (ha : 1 < |a|) (he : ∀ i, u (f i) = a * u i) : ∀ i, u i = 0 := by
  intro i
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|)
    ⟨i, Finset.mem_univ i⟩
  have hl := hk (f k) (Finset.mem_univ _)
  rw [he, abs_mul] at hl
  have h : |u k| ≤ 0 := by
    by_contra! h
    exact (not_lt.mpr hl) (lt_mul_of_one_lt_left h ha)
  exact abs_nonpos_iff.mp ((hk i (Finset.mem_univ _)).trans h)

/-- Solve the duplication recurrence by injectivity in finite dimension. -/
theorem height_exists {α : Type} [Fintype α] (f : α → α) (D : α → ℚ) :
    ∃ L : α → ℚ, ∀ i, L (f i) - 4 * L i = D i := by
  let T : (α → ℚ) →ₗ[ℚ] (α → ℚ) :=
    { toFun := fun L i => L (f i) - 4 * L i
      map_add' := by intro x y; funext i; simp only [Pi.add_apply]; ring
      map_smul' := by intro a x; funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hi : Function.Injective T := by
    intro x y h
    have hd : ∀ i, (x-y) (f i) = 4 * (x-y) i := by
      intro i
      have ht : x (f i) - 4 * x i = y (f i) - 4 * y i := congrFun h i
      simp only [Pi.sub_apply]
      linarith
    exact sub_eq_zero.mp (funext (growth_zero f (x-y) 4 (by norm_num) hd))
  obtain ⟨L, hL⟩ := (LinearMap.injective_iff_surjective.mp hi) D
  exact ⟨L, fun i => congrFun hL i⟩

variable {n : ℕ} [Fact n.Prime]

lemma cast_ne {i : ℕ} (hi : 0 < i) (hin : i < n) : (i : ZMod n) ≠ 0 :=
  fun he => Nat.not_dvd_of_pos_of_lt hi hin ((ZMod.natCast_eq_zero_iff i n).mp he)

lemma two_ne (hn : 5 ≤ n) : (2 : ZMod n) ≠ 0 := by
  simpa using cast_ne (n:=n) (i:=2) (by decide) (by omega)

lemma valid_transform (hn : 5 ≤ n) {i j : ZMod n} (h : Valid i j) :
    Valid (i+j) (i-j) := by
  refine ⟨fun he => h.2.2.2 (eq_neg_of_add_eq_zero_left he), sub_ne_zero.mpr h.2.2.1, ?_, ?_⟩
  · intro he
    apply mul_ne_zero (two_ne hn) h.2.1
    linear_combination he
  · intro he
    apply mul_ne_zero (two_ne hn) h.1
    linear_combination he

lemma nonempty_pairs (hn : 5 ≤ n) : Valid (1 : ZMod n) 2 := by
  refine ⟨one_ne_zero, two_ne hn, ?_, ?_⟩
  · intro he
    apply (one_ne_zero : (1 : ZMod n) ≠ 0)
    linear_combination -he
  · intro he
    apply cast_ne (n := n) (i := 3) (by decide) (by omega)
    push_cast
    linear_combination he

/-- The chord relation determines the pair values from one potential. -/
theorem potential (hn : 5 ≤ n) (f : ZMod n → ZMod n → ℚ) (D : ZMod n → ℚ)
    (hD : ∀ i, D (-i) = D i)
    (hr : ∀ i j, Valid i j → f (i+j) (i-j) + 2 * f i j = D i + D j) :
    ∃ L : ZMod n → ℚ, (∀ i, L (-i) = L i) ∧ ∀ i j, Valid i j →
      f i j = L (i+j) + L (i-j) - 2 * L i - 2 * L j := by
  classical
  obtain ⟨L, h⟩ := height_exists (fun i => i+i) D
  have hl : ∀ i, L (-i) = L i := by
    have e : ∀ i, (L (-(i+i)) - L (i+i)) = 4 * (L (-i) - L i) := by
      intro i
      have h' := h (-i)
      rw [hD, ← neg_add] at h'
      linarith [h i]
    exact fun i => sub_eq_zero.mp (growth_zero (fun j => j+j) (fun j => L (-j)-L j)
      4 (by norm_num) e i)
  refine ⟨L, hl, ?_⟩
  let A := {z : ZMod n × ZMod n // Valid z.1 z.2}
  let F : A → A := fun z => ⟨(z.val.1+z.val.2,z.val.1-z.val.2), valid_transform hn z.property⟩
  let R : A → ℚ := fun z =>
    f z.val.1 z.val.2 - (L (z.val.1+z.val.2)+L (z.val.1-z.val.2)-2*L z.val.1-2*L z.val.2)
  have he : ∀ z, R (F z) = -2 * R z := by
    rintro ⟨⟨i,j⟩, hv⟩
    dsimp only [R,F]
    rw [show i+j+(i-j)=i+i by abel, show i+j-(i-j)=j+j by abel]
    linarith [h i, h j, hr i j hv]
  intro i j hij
  exact sub_eq_zero.mp (growth_zero F R (-2) (by norm_num) he ⟨(i,j),hij⟩)

end PlaneWard

namespace PlaneWard
open WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {n : ℕ} [Fact n.Prime]

def orbitMap {G : Type} [AddCommGroup G] (P : G) (ho : addOrderOf P = n) :
    ZMod n →+ G where
  toFun i := i.val • P
  map_zero' := by simp
  map_add' i j := by
    have z := mod_addOrderOf_nsmul P (i.val+j.val)
    rw [ho] at z
    rw [ZMod.val_add, z, add_smul]

lemma orbit_injective {G : Type} [AddCommGroup G] (P : G) (ho : addOrderOf P = n) :
    Function.Injective (orbitMap P ho) := by
  intro i j h
  have he : (i-j).val • P = 0 := by
    change orbitMap P ho (i-j) = 0
    rw [map_sub, h, sub_self]
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  rw [ho] at hd
  exact sub_eq_zero.mp ((ZMod.natCast_zmod_val (i-j)).symm.trans
    ((ZMod.natCast_eq_zero_iff _ n).mpr hd))

variable {E : WeierstrassCurve ℚ} [E.IsShortNF]
variable (f : ZMod n →+ E.toAffine.Point)

def diff (i j : ZMod n) : ℚ := X (f i) - X (f j)

omit [E.IsShortNF] in
lemma diff_ne (hi : Function.Injective f) {i j : ZMod n} (h : Valid i j) :
    diff f i j ≠ 0 := by
  apply sub_ne_zero.mpr
  exact apart (fun e => h.1 (hi (e.trans (map_zero f).symm)))
    (fun e => h.2.1 (hi (e.trans (map_zero f).symm)))
    (fun e => h.2.2.1 (hi e)) (fun e => h.2.2.2 (hi (e.trans (map_neg f j).symm)))

/-- Subtract the two chord equations before taking valuations. -/
lemma difference_formula (hi : Function.Injective f) {i j : ZMod n} (h : Valid i j) :
    (diff f i j)^2 * diff f (i+j) (i-j) = -((2 * Y (f i)) * (2 * Y (f j))) := by
  have p : f i ≠ 0 := fun e => h.1 (hi (e.trans (map_zero f).symm))
  have q : f j ≠ 0 := fun e => h.2.1 (hi (e.trans (map_zero f).symm))
  have hx : X (f i) ≠ X (f j) := sub_ne_zero.mp (diff_ne f hi h)
  unfold diff
  rw [map_add, map_sub]
  linear_combination both p q hx - chord p q hx

variable (p : ℕ) [Fact p.Prime]

def value (i j : ZMod n) : ℚ := padicValRat p (diff f i j)
def vertical (i : ZMod n) : ℚ := padicValRat p (2 * Y (f i))

omit [Fact p.Prime] in
lemma vertical_even (i : ZMod n) : vertical f p (-i) = vertical f p i := by
  have e : Y (-(f i)) = -Y (f i) := by
    cases f i with
    | zero => change (0 : ℚ) = -0; simp
    | some x y h => simp [Point.neg_some, Y, negY, toAffine]
  unfold vertical
  rw [map_neg, e, mul_neg, padicValRat.neg]

lemma value_formula (hn : 5 ≤ n) (hi : Function.Injective f)
    (i j : ZMod n) (h : Valid i j) :
    value f p (i+j) (i-j) + 2 * value f p i j = vertical f p i + vertical f p j := by
  have hx := pow_ne_zero 2 (diff_ne f hi h)
  have hz := diff_ne f hi (valid_transform hn h)
  have eq := difference_formula f hi h
  have nz := mul_ne_zero hx hz
  rw [eq, neg_ne_zero] at nz
  have e := congrArg (padicValRat p) eq
  rw [padicValRat.mul hx hz, padicValRat.pow, padicValRat.neg,
    padicValRat.mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at e
  unfold value vertical
  norm_cast
  norm_num at e
  linarith

omit [E.IsShortNF] in
lemma ultrametric (hi : Function.Injective f) (i j k : ZMod n) (h : Valid i k) :
    min (value f p i j) (value f p j k) ≤ value f p i k := by
  have e : diff f i j + diff f j k = diff f i k := by unfold diff; ring
  have le := padicValRat.min_le_padicValRat_add (p:=p) (e.symm ▸ diff_ne f hi h :
    diff f i j + diff f j k ≠ 0)
  rw [e] at le
  unfold value
  exact_mod_cast le

end
end PlaneWard

namespace PlaneWard
open WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
variable {n : ℕ} [Fact n.Prime] {E : WeierstrassCurve ℚ} [E.IsShortNF]

/-- At every rational prime the distances between primitive integral
coordinates form a single arithmetic progression, with cyclic labels.
The calculation includes residue characteristics two and three. -/
theorem progression (hn : 7 ≤ n) (f : ZMod n →+ E.toAffine.Point)
    (hf : Function.Injective f) (x : ZMod n → ℤ) {a : ℚ} (ha : a ≠ 0)
    (hx : ∀ i j, Valid i j → ((x i - x j : ℤ) : ℚ) = a * diff f i j)
    (p : ℕ) [Fact p.Prime] (h0 : ∃ i j, Valid i j ∧ ¬ (p : ℤ) ∣ x i - x j) :
    ∃ u : ZMod n, u ≠ 0 ∧ ∃ d : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → 2*j < n →
      padicValInt p (x (i • u) - x (j • u)) = (i-1) * d := by
  let c := (padicValRat p a : ℚ)
  let g : ZMod n → ZMod n → ℚ := fun i j => (padicValInt p (x i - x j) : ℚ)
  have hg (i j : ZMod n) (h : Valid i j) : g i j = c + value f p i j := by
    have ht := hx i j h
    have e := congrArg (padicValRat p) ht
    rw [padicValRat.of_int, padicValRat.mul ha (diff_ne f hf h)] at e
    dsimp only [g, c, value]
    exact_mod_cast e
  obtain ⟨L, hl, hL⟩ := potential (by omega : 5 ≤ n) (value f p) (vertical f p)
    (vertical_even f p) (value_formula f p (by omega) hf)
  let A := fun i => L i - c / 2
  have hA : ∀ i, A (-i) = A i := fun i => by simp only [A, hl]
  have he : ∀ i j, Valid i j → g i j = A (i+j) + A (i-j) - 2*A i - 2*A j := by
    intro i j h
    rw [hg i j h, hL i j h]
    unfold A
    ring
  have hpos : ∀ i j, Valid i j → 0 ≤ g i j := by
    intro i j _
    unfold g
    positivity
  have hz : ∃ i j, Valid i j ∧ g i j = 0 := by
    obtain ⟨i,j,h,hp⟩ := h0
    exact ⟨i,j,h,by simp [g,padicValInt.eq_zero_of_not_dvd hp]⟩
  have ht : ∀ i j k, Valid i j → Valid j k → Valid i k → min (g i j) (g j k) ≤ g i k := by
    intro i j k ij jk ik
    rw [hg i j ij, hg j k jk, hg i k ik, min_add_add_left]
    linarith only [ultrametric f p hf i j k ik]
  obtain ⟨u,hu,d,_,hd⟩ := classify (by omega : 5 ≤ n) A g hA he hpos hz ht
  let m := padicValInt p (x ((2 : ℕ) • u) - x ((3 : ℕ) • u))
  have hm : (m : ℚ) = d := by
    have h := hd 2 3 (by decide) (by decide) (by omega)
    norm_num only [Nat.cast_ofNat, show (2 : ℚ) - 1 = 1 by norm_num, one_mul] at h
    exact h
  refine ⟨u, hu, m, ?_⟩
  intro i j hi hij hj
  have e := hd i j hi hij hj
  rw [← hm, ← Nat.cast_one, ← Nat.cast_sub hi] at e
  dsimp only [g] at e
  exact_mod_cast e

end PlaneWard

namespace PlaneWard
open WardMin
open scoped nonZeroDivisors

private theorem adapter_pair {n : ℕ} [Fact n.Prime] (hn : 7 ≤ n) :
    Valid (1 : ZMod n) 2 := by
  have cast_ne (i : ℕ) (hi : 0 < i) (hin : i < n) : (i : ZMod n) ≠ 0 :=
    fun he => Nat.not_dvd_of_pos_of_lt hi hin ((ZMod.natCast_eq_zero_iff i n).mp he)
  refine ⟨one_ne_zero, ?_, ?_, ?_⟩
  · simpa using cast_ne 2 (by decide) (by omega)
  · intro he
    apply (one_ne_zero : (1 : ZMod n) ≠ 0)
    linear_combination -he
  · intro he
    apply cast_ne 3 (by decide) (by omega)
    push_cast
    linear_combination he

/-- A generator of the fractional ideal of differences gives primitive coordinates. -/
theorem integer_adapter {n : ℕ} [Fact n.Prime] (hn : 7 ≤ n) (X : ZMod n → ℚ)
    (hX : ∀ i j, Valid i j → X i ≠ X j) :
    ∃ (x : ZMod n → ℤ) (a : ℚ), a ≠ 0 ∧
      (∀ i j, i ≠ 0 → j ≠ 0 → ((x i - x j : ℤ) : ℚ) = a * (X i - X j)) ∧
      ∀ p : ℕ, p.Prime → ∃ i j, Valid i j ∧ ¬ (p : ℤ) ∣ x i - x j := by
  classical
  let S : Set ℚ := {q | ∃ i j, Valid i j ∧ q = X i - X j}
  have hS : S.Finite := by
    apply (Set.finite_range (fun u : ZMod n × ZMod n => X u.1 - X u.2)).subset
    rintro q ⟨i, j, _, rfl⟩
    exact ⟨(i,j), rfl⟩
  let I := Submodule.span ℤ S
  have hfg : I.FG := Submodule.fg_span hS
  let J : FractionalIdeal ℤ⁰ ℚ := ⟨I, FractionalIdeal.isFractional_of_fg hfg⟩
  have hI : I.IsPrincipal := FractionalIdeal.isPrincipal J
  let g := Submodule.IsPrincipal.generator I
  have mem (i j : ZMod n) (h : Valid i j) : X i - X j ∈ I :=
    Submodule.subset_span (show X i - X j ∈ S from ⟨i,j,h,rfl⟩)
  have h12 : Valid (1 : ZMod n) 2 := adapter_pair hn
  have hg : g ≠ 0 := by
    intro he
    obtain ⟨z, hz⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp (mem 1 2 h12)
    change X 1 - X 2 = z • g at hz
    rw [he, smul_zero] at hz
    exact hX 1 2 h12 (sub_eq_zero.mp hz)
  have hbase (i : ZMod n) (hi : i ≠ 0) : X i - X 1 ∈ I := by
    by_cases e : i = 1
    · rw [e, sub_self]
      exact I.zero_mem
    by_cases e' : i = -1
    · have hv : Valid i 2 := by
        refine ⟨hi, h12.2.1, ?_, ?_⟩
        · intro h
          exact h12.2.2.2 (neg_eq_iff_eq_neg.mp (e'.symm.trans h))
        · intro h
          exact h12.2.2.1 (neg_injective (e'.symm.trans h))
      rw [show X i - X 1 = (X i - X 2) - (X 1 - X 2) by ring]
      exact I.sub_mem (mem i 2 hv) (mem 1 2 h12)
    exact mem i 1 ⟨hi, one_ne_zero, e, e'⟩
  have hcoords (i : ZMod n) : ∃ z : ℤ, i ≠ 0 → X i - X 1 = z • g := by
    by_cases hi : i = 0
    · exact ⟨0, fun h => (h hi).elim⟩
    obtain ⟨z, hz⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp (hbase i hi)
    exact ⟨z, fun _ => hz⟩
  choose x hx using hcoords
  have diff (i j : ZMod n) (hi : i ≠ 0) (hj : j ≠ 0) :
      X i - X j = (x i - x j) • g := by
    rw [sub_smul, ← hx i hi, ← hx j hj]
    ring
  refine ⟨x, g⁻¹, inv_ne_zero hg, ?_, ?_⟩
  · intro i j hi hj
    rw [diff i j hi hj, zsmul_eq_mul, mul_comm _ g, inv_mul_cancel_left₀ hg]
  · intro p hp
    by_contra! bad
    have hle : I ≤ Submodule.span ℤ ({(p : ℤ) • g} : Set ℚ) := by
      apply Submodule.span_le.mpr
      rintro q ⟨i, j, hv, rfl⟩
      obtain ⟨k, hk⟩ := bad i j hv
      rw [diff i j hv.1 hv.2.1, hk, mul_comm, mul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨k, rfl⟩
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hle (Submodule.IsPrincipal.generator_mem I))
    change k • (p : ℤ) • g = g at hk
    rw [← mul_smul, zsmul_eq_mul] at hk
    have h1 : k * (p : ℤ) = 1 := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_one]
      exact mul_right_cancel₀ hg (hk.trans (one_mul g).symm)
    apply hp.not_dvd_one
    exact Int.natCast_dvd_natCast.mp ⟨k, by rw [Nat.cast_one, mul_comm, h1]⟩

end PlaneWard

namespace WardMin

variable {n : ℕ} [Fact n.Prime]

def slices (x : ZMod n → ℤ) (u : ZMod n) (i : Fin (n/2)) : ℤ :=
  x ((i.val + 1) • u)

lemma upper_half (hn : 7 ≤ n) (i : Fin (n/2)) : 2 * (i.val+1) < n := by
  obtain ⟨k, hk⟩ := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  omega

lemma slices_ne {x : ZMod n → ℤ} (hn : 7 ≤ n) (hx : ∀ i j, Valid i j → x i - x j ≠ 0)
    {u : ZMod n} (hu : u ≠ 0) {i j : Fin (n/2)} (h : i < j) :
    slices x u i - slices x u j ≠ 0 := by
  have h2 := upper_half hn j
  have h1 : i.val < j.val := h
  exact hx _ _ (Spectrum.pair hu (by omega) (by omega) (by omega))

lemma slices_inj {x : ZMod n → ℤ} (hn : 7 ≤ n) (hx : ∀ i j, Valid i j → x i - x j ≠ 0)
    {u : ZMod n} (hu : u ≠ 0) : Function.Injective (slices x u) := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (slices_ne hn hx hu h (sub_eq_zero.mpr e)).elim
  · exact h
  · exact (slices_ne hn hx hu h (sub_eq_zero.mpr e.symm)).elim

theorem step_pos {x : ZMod n → ℤ} (hn : 7 ≤ n) (hx : ∀ i j, Valid i j → x i - x j ≠ 0)
    {p : ℕ} [Fact p.Prime] (hsmall : 2*p+1 < n) {u : ZMod n} (hu : u ≠ 0)
    {d : ℕ} (hv : ∀ i j : ℕ, 1 ≤ i → i < j → 2*j < n →
      padicValInt p (x (i • u) - x (j • u)) = (i-1)*d) : 0 < d := by
  let f := fun i : Fin (n/2) => (slices x u i : ZMod p)
  have size : Fintype.card (ZMod p) < Fintype.card (Fin (n/2)) := by
    rw [ZMod.card,Fintype.card_fin]
    omega
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f size
  have aux (i j : Fin (n/2)) (h : i < j) (he : f i = f j) : 0 < d := by
    have hdiv : (p : ℤ)^1 ∣ slices x u i - slices x u j := by
      rw [pow_one]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp he.symm
    have hle := ((padicValInt_dvd_iff 1 _).mp hdiv).resolve_left (slices_ne hn hx hu h)
    unfold slices at hle
    rw [hv _ _ (by omega) (Nat.succ_lt_succ h) (upper_half hn j)] at hle
    exact Nat.pos_of_ne_zero fun e => by simp [e] at hle
  exact (lt_or_gt_of_ne ne).elim (fun h => aux a b h eq) (fun h => aux b a h eq.symm)

lemma representatives {u : ZMod n} (hu : u ≠ 0) {a : ZMod n} (ha : a ≠ 0) :
    ∃ i : Fin (n/2), (i.val+1) • u = a ∨ (i.val+1) • u = -a := by
  let k := (a/u).val
  have hk : k < n := ZMod.val_lt _
  have eq : k • u = a := by
    rw [nsmul_eq_mul,show (k : ZMod n) = a/u from ZMod.natCast_zmod_val _, div_mul_cancel₀ _ hu]
  have hk0 : k ≠ 0 := fun e => ha (by rw [← eq,e,zero_smul])
  by_cases hsmall : k ≤ n/2
  · refine ⟨⟨k-1,by omega⟩,Or.inl ?_⟩
    change (k-1+1) • u = a
    rwa [Nat.sub_add_cancel (by omega)]
  · refine ⟨⟨n-k-1,by omega⟩,Or.inr ?_⟩
    change (n-k-1+1) • u = -a
    rw [Nat.sub_add_cancel (by omega), sub_nsmul u hk.le, eq,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add]

lemma reindex {x : ZMod n → ℤ} (hn : 7 ≤ n) (hx : ∀ i j, Valid i j → x i - x j ≠ 0)
    (hs : ∀ i, x (-i) = x i) {u v : ZMod n} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (n/2)), ∀ i, slices x u (σ i) = slices x v i := by
  have hit (i : Fin (n/2)) : ∃ j, slices x u j = slices x v i := by
    have bound := upper_half hn i
    have h0 := Spectrum.smul_ne hv (by omega : 1 ≤ i.val+1) (by omega : i.val+1 < n)
    obtain ⟨j,h | h⟩ := representatives hu h0
    · exact ⟨j,congrArg x h⟩
    · exact ⟨j,(congrArg x h).trans (hs _)⟩
  choose σ hσ using hit
  have hi : Function.Injective σ := by
    intro i j eq
    apply slices_inj hn hx hv
    rw [← hσ, ← hσ, eq]
  exact ⟨Equiv.ofBijective σ ⟨hi, Finite.injective_iff_surjective.mp hi⟩, hσ⟩

lemma step_sum (m : ℕ) : (∑ i ∈ Finset.range m, (m-1-i)*i) = m.choose 3 := by
  have line (a : ℕ) : (∑ i ∈ Finset.range a, i) = a.choose 2 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ a 1, Nat.choose_one_right, add_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.choose_succ_succ m 2]
    simp only [Nat.add_sub_cancel, Nat.sub_self, zero_mul, add_zero]
    rw [← ih, ← line, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    rw [show m-i = 1+(m-1-i) by omega, add_mul, one_mul]

lemma triangle_sum (m d : ℕ) :
    (∑ i : Fin m, ∑ _j ∈ Finset.Ioi i, i.val*d) = m.choose 3 * d := by
  simp only [Finset.sum_const, smul_eq_mul, Fin.card_Ioi, ← mul_assoc]
  rw [← Finset.sum_mul, Finset.sum_fin_eq_sum_range, ← step_sum]
  apply congrArg (fun a => a * d)
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dite_eq_left (Finset.mem_range.mp hi)]

lemma val_prod {α : Type} {p : ℕ} [Fact p.Prime] (S : Finset α) (f : α → ℤ)
    (hf : ∀ i ∈ S, f i ≠ 0) :
    padicValInt p (∏ i ∈ S, f i) = ∑ i ∈ S, padicValInt p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hS : ∀ i ∈ S, f i ≠ 0 := fun i h => hf i (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValInt.mul (hf a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hS), ih hS]

lemma det_ne {x : ZMod n → ℤ} (hn : 7 ≤ n) (hx : ∀ i j, Valid i j → x i - x j ≠ 0)
    {v : ZMod n} (hv : v ≠ 0) : (Matrix.vandermonde (slices x v)).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr (slices_inj hn hx hv)

theorem det_value {x : ZMod n → ℤ} (hn : 7 ≤ n)
    (hx : ∀ i j, Valid i j → x i - x j ≠ 0) (hs : ∀ i, x (-i) = x i)
    {p : ℕ} [Fact p.Prime] {u : ZMod n} (hu : u ≠ 0)
    {d : ℕ} (hv : ∀ i j : ℕ, 1 ≤ i → i < j → 2*j < n →
      padicValInt p (x (i • u) - x (j • u)) = (i-1)*d)
    {v : ZMod n} (hvn : v ≠ 0) :
    padicValInt p (Matrix.vandermonde (slices x v)).det = (n/2).choose 3 * d := by
  obtain ⟨σ,hσ⟩ := reindex hn hx hs hu hvn
  have sub : Matrix.vandermonde (slices x v) =
      (Matrix.vandermonde (slices x u)).submatrix σ id := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.vandermonde_apply, hσ, id_eq]
  have same : padicValInt p (Matrix.vandermonde (slices x v)).det =
      padicValInt p (Matrix.vandermonde (slices x u)).det := by
    rw [sub,Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h,padicValInt]
  have hne (i : Fin (n/2)) (j : Fin (n/2)) (h : j ∈ Finset.Ioi i) :
      slices x u j - slices x u i ≠ 0 := by
    rw [← neg_sub (slices x u i) (slices x u j)]
    exact neg_ne_zero.mpr (slices_ne hn hx hu (Finset.mem_Ioi.mp h))
  rw [same, Matrix.det_vandermonde, val_prod _ _ (fun i _ =>
    Finset.prod_ne_zero_iff.mpr (hne i)), ← triangle_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_prod _ _ (hne i)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have lt : i < j := Finset.mem_Ioi.mp hj
  rw [← neg_sub (slices x u i) (slices x u j)]
  have h := hv (i.val+1) (j.val+1) (by omega) (Nat.succ_lt_succ lt) (upper_half hn j)
  simpa only [padicValInt, Int.natAbs_neg, slices, Nat.add_sub_cancel] using h

def primeSet (n : ℕ) := (Finset.range n).filter (fun p => p.Prime ∧ 2*p+1 < n)

def Pattern (x : ZMod n → ℤ) (p : ℕ) : Prop :=
  ∃ u : ZMod n, u ≠ 0 ∧ ∃ d : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → 2*j < n →
    padicValInt p (x (i • u) - x (j • u)) = (i-1)*d

theorem primorial_dvd {x : ZMod n → ℤ} (hn : 7 ≤ n)
    (hx : ∀ i j, Valid i j → x i - x j ≠ 0) (hs : ∀ i, x (-i) = x i)
    (ha : ∀ p : ℕ, p.Prime → Pattern x p)
    {v : ZMod n} (hvn : v ≠ 0) :
    (∏ p ∈ primeSet n, (p : ℤ)) ^ ((n/2).choose 3) ∣
      (Matrix.vandermonde (slices x v)).det := by
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq ne
    have pp := (Finset.mem_filter.mp hp).2.1
    have pq := (Finset.mem_filter.mp hq).2.1
    exact ((Nat.coprime_primes pp pq).mpr ne).isCoprime.pow
  intro p hp
  obtain ⟨pp,small⟩ := (Finset.mem_filter.mp hp).2
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨u,hu,d,hd⟩ := ha p pp
  have pos := step_pos hn hx small hu hd
  rw [padicValInt_dvd_iff,det_value hn hx hs hu hd hvn]
  exact Or.inr (Nat.le_mul_of_pos_right _ pos)

theorem perfect_power {x : ZMod n → ℤ} (hn : 7 ≤ n)
    (hx : ∀ i j, Valid i j → x i - x j ≠ 0) (hs : ∀ i, x (-i) = x i)
    (ha : ∀ p : ℕ, p.Prime → Pattern x p)
    {v : ZMod n} (hvn : v ≠ 0) :
    ∃ a : ℕ, (Matrix.vandermonde (slices x v)).det.natAbs = a ^ ((n/2).choose 3) := by
  let z := (Matrix.vandermonde (slices x v)).det.natAbs
  let e := (n/2).choose 3
  have nz : z ≠ 0 := fun h => det_ne hn hx hvn (Int.natAbs_eq_zero.mp h)
  refine ⟨∏ p ∈ z.primeFactors, p ^ (z.factorization p / e), ?_⟩
  change z = _ ^ e
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization nz).trans (Finset.prod_congr rfl ?_)
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨u,hu,d,hd⟩ := ha p pp
  have h : e ∣ z.factorization p := by
    rw [Nat.factorization_def _ pp]
    exact ⟨d, det_value hn hx hs hu hd hvn⟩
  rw [← pow_mul, Nat.div_mul_cancel h]

theorem global_scale {x : ZMod n → ℤ} (hn : 7 ≤ n)
    (hx : ∀ i j, Valid i j → x i - x j ≠ 0) (hs : ∀ i, x (-i) = x i)
    (ha : ∀ p : ℕ, p.Prime → Pattern x p)
    {v : ZMod n} (hvn : v ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ (∏ p ∈ primeSet n, p) ∣ a ∧
      (Matrix.vandermonde (slices x v)).det.natAbs = a ^ ((n/2).choose 3) := by
  obtain ⟨a,ha'⟩ := perfect_power hn hx hs ha hvn
  have ne : (n/2).choose 3 ≠ 0 := (Nat.choose_pos (by omega : 3 ≤ n/2)).ne'
  refine ⟨a, Nat.pos_of_ne_zero ?_, ?_, ha'⟩
  · intro eq
    rw [eq, zero_pow ne] at ha'
    exact det_ne hn hx hvn (Int.natAbs_eq_zero.mp ha')
  · have hd := primorial_dvd hn hx hs ha hvn
    rw [← Finset.prod_natCast, ← Nat.cast_pow, Int.natCast_dvd, ha'] at hd
    exact (Nat.pow_dvd_pow_iff ne).mp hd

theorem scale_step {x : ZMod n → ℤ} (hn : 7 ≤ n)
    (hx : ∀ i j, Valid i j → x i - x j ≠ 0) (hs : ∀ i, x (-i) = x i)
    {p : ℕ} [hp : Fact p.Prime] {u : ZMod n} (hu : u ≠ 0)
    {d : ℕ} (hv : ∀ i j : ℕ, 1 ≤ i → i < j → 2*j < n →
      padicValInt p (x (i • u) - x (j • u)) = (i-1)*d)
    {v : ZMod n} (hvn : v ≠ 0) {a : ℕ}
    (ha : (Matrix.vandermonde (slices x v)).det.natAbs = a ^ ((n/2).choose 3)) :
    a.factorization p = d := by
  have hd := det_value hn hx hs hu hv hvn
  rw [padicValInt, ha, ← Nat.factorization_def _ hp.out, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at hd
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega : 3 ≤ n/2)) hd
end WardMin

namespace PlaneWard
open WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

def Configuration (n : ℕ) [Fact n.Prime] (x : ZMod n → ℤ) : Prop :=
  (∀ i j, Valid i j → x i - x j ≠ 0) ∧ (∀ i, x (-i) = x i) ∧
  ∀ p : ℕ, p.Prime → Pattern x p

theorem integral_data {n : ℕ} [Fact n.Prime] (hn : 7 ≤ n)
    {E : WeierstrassCurve ℚ} [E.IsShortNF] (f : ZMod n →+ E.toAffine.Point)
    (hf : Function.Injective f) :
    ∃ x : ZMod n → ℤ, Configuration n x := by
  obtain ⟨x,a,ha,hx,h0⟩ := integer_adapter hn (fun i => X (f i))
    (fun i j h => sub_ne_zero.mp (diff_ne f hf h))
  refine ⟨x,?_,?_,?_⟩
  · intro i j h e
    have ht := hx i j h.1 h.2.1
    rw [e, Int.cast_zero] at ht
    exact mul_ne_zero ha (diff_ne f hf h) ht.symm
  · intro i
    by_cases hi : i = 0
    · simp only [hi, neg_zero]
    have he : X (-(f i)) = X (f i) := by
      cases f i with
      | zero => rfl
      | some x y h => simp [Point.neg_some,X]
    have e := hx (-i) i (neg_ne_zero.mpr hi) hi
    rw [map_neg,he,sub_self,mul_zero] at e
    apply sub_eq_zero.mp
    exact_mod_cast e
  · intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    exact progression hn f hf x ha (fun i j h => hx i j h.1 h.2.1) p (h0 p hp)

theorem configuration {n : ℕ} [Fact n.Prime] (hn : 7 ≤ n)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = n) : ∃ x : ZMod n → ℤ, Configuration n x := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  let e := (Point.equivVariableChange E c).symm
  have hq : addOrderOf (e P) = n := (e.addOrderOf_eq P).trans ho
  exact integral_data hn (orbitMap (e P) hq) (orbit_injective _ hq)

end PlaneWard

namespace PlaneSum

/-- Divide the two adjacent distances and their sum by the same gcd. -/
private theorem adjacent (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ ∀ p : ℕ,
      (a * b * (a + b)).factorization p =
        u.factorization p + v.factorization p + (u + v).factorization p -
          3 * min (min (u.factorization p) (v.factorization p)) ((u + v).factorization p) := by
  obtain ⟨a,b,hab,ea,eb⟩ := Nat.exists_coprime u v
  let g := Nat.gcd u v
  have ha : 0 < a := Nat.pos_of_mul_pos_right (ea ▸ hu : 0 < a * g)
  have hb : 0 < b := Nat.pos_of_mul_pos_right (eb ▸ hv : 0 < b * g)
  have hg : 0 < g := Nat.pos_of_mul_pos_left (ea ▸ hu : 0 < a * g)
  have hs : 0 < a + b := by omega
  have es : u + v = (a + b) * g := by rw [add_mul]; exact congrArg₂ (· + ·) ea eb
  refine ⟨a,b,ha,hb,hab,?_⟩
  intro p
  have hm : g.factorization p = min (u.factorization p) (v.factorization p) := by
    unfold g
    rw [Nat.factorization_gcd hu.ne' hv.ne']
    rfl
  have factors (k l : ℕ) (hk : 0 < k) (e : l = k * g) :
      l.factorization p = k.factorization p + g.factorization p := by
    rw [e, Nat.factorization_mul hk.ne' hg.ne', Finsupp.add_apply]
  rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' hs.ne',
    Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, Finsupp.add_apply,
    ← hm, factors a u ha ea, factors b v hb eb, factors (a + b) (u + v) hs es]
  omega

/-- The three integer distances yield a primitive sum, and each prime
loses three times its minimal valuation under this normalization. -/
theorem triple (x y z : ℤ) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ ∀ p : ℕ, p.Prime →
      (a * b * (a + b)).factorization p =
        padicValInt p (x-y) + padicValInt p (y-z) + padicValInt p (x-z) -
        3 * min (min (padicValInt p (x-y)) (padicValInt p (y-z))) (padicValInt p (x-z)) := by
  let u := (x-y).natAbs
  let v := (y-z).natAbs
  let w := (x-z).natAbs
  have hu : 0 < u := Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
  have hv : 0 < v := Int.natAbs_pos.mpr (sub_ne_zero.mpr hyz)
  have hw : 0 < w := Int.natAbs_pos.mpr (sub_ne_zero.mpr hxz)
  have distances : u + v = w ∨ u + w = v ∨ v + w = u := by
    unfold u v w
    omega
  have val (p : ℕ) (hp : p.Prime) (s : ℤ) : padicValInt p s = s.natAbs.factorization p :=
    (Nat.factorization_def _ hp).symm
  rcases distances with h | h | h
  · obtain ⟨a,b,ha,hb,hc,he⟩ := adjacent u v hu hv
    refine ⟨a,b,ha,hb,hc,fun p hp => ?_⟩
    rw [val p hp, val p hp, val p hp, he, h]
  · obtain ⟨a,b,ha,hb,hc,he⟩ := adjacent u w hu hw
    refine ⟨a,b,ha,hb,hc,fun p hp => ?_⟩
    rw [val p hp, val p hp, val p hp, he, h]
    unfold u v w
    omega
  · obtain ⟨a,b,ha,hb,hc,he⟩ := adjacent v w hv hw
    refine ⟨a,b,ha,hb,hc,fun p hp => ?_⟩
    rw [val p hp, val p hp, val p hp, he, h]
    unfold u v w
    omega

end PlaneSum

namespace PlaneSum

def triples (m : ℕ) : Finset (Fin m × Fin m × Fin m) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2

def gap (a b c : ℕ) := min a b + min b c + min a c - 3 * min (min a b) c

variable {m : ℕ}

/-- Reflect the least coordinate in the interval below the second one. -/
private def lower (x y z : Fin m) : Fin m :=
  if x.val < min y.val z.val then ⟨min y.val z.val - (x.val + 1), by omega⟩ else x

private theorem lower_val (x y z : Fin m) :
    (lower x y z).val = if x.val < min y.val z.val then min y.val z.val - (x.val + 1)
      else x.val := by
  unfold lower
  split <;> rfl

private def reflect (t : Fin m × Fin m × Fin m) : Fin m × Fin m × Fin m :=
  (lower t.1 t.2.1 t.2.2, lower t.2.1 t.2.2 t.1, lower t.2.2 t.1 t.2.1)

private theorem lower_ne (x y z : Fin m) (h : x ≠ y) :
    lower x y z ≠ lower y z x := by
  rw [Ne, Fin.ext_iff, lower_val, lower_val]
  split_ifs <;> omega

private theorem reflect_mem (t : Fin m × Fin m × Fin m) (ht : t ∈ triples m) :
    reflect t ∈ triples m := by
  simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨lower_ne _ _ _ ht.1, lower_ne _ _ _ ht.2.1, (lower_ne _ _ _ ht.2.2.symm).symm⟩

private theorem lower_twice (x y z : Fin m) :
    lower (lower x y z) (lower y z x) (lower z x y) = x := by
  apply Fin.ext
  simp only [lower_val]
  split_ifs <;> omega

private theorem reflect_twice (t : Fin m × Fin m × Fin m) : reflect (reflect t) = t := by
  simp only [reflect, lower_twice]

private def distance (t : Fin m × Fin m × Fin m) : ℕ :=
  gap t.1.val t.2.1.val t.2.2.val

private def edge (t : Fin m × Fin m × Fin m) : ℕ :=
  min (min t.1.val t.2.1.val) t.2.2.val + 1

private theorem reflect_gap (t : Fin m × Fin m × Fin m) (ht : t ∈ triples m) :
    edge t = distance (reflect t) := by
  obtain ⟨x,y,z⟩ := t
  simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  simp only [distance, gap, edge, reflect, lower_val]
  split_ifs <;> omega

private theorem edge_sum (m : ℕ) :
    ∑ t ∈ triples m, edge t = ∑ t ∈ triples m, distance t := by
  exact Finset.sum_bij' (fun t _ => reflect t) (fun t _ => reflect t) reflect_mem reflect_mem
    (fun t _ => reflect_twice t) (fun t _ => reflect_twice t) reflect_gap

private def rename (r : Fin m ≃ Fin m) := r.prodCongr (r.prodCongr r)

private theorem rename_sum (f : Fin m × Fin m × Fin m → ℕ) (r : Fin m ≃ Fin m) :
    ∑ t ∈ triples m, f (rename r t) = ∑ t ∈ triples m, f t := by
  refine Finset.sum_equiv (rename r) ?_ (fun _ _ => rfl)
  intro t
  simp [triples, rename]

private theorem four_lengths (t : Fin m × Fin m × Fin m) :
    edge t + distance t + edge (rename Fin.revPerm t) + distance (rename Fin.revPerm t)
      = m + 1 := by
  obtain ⟨x,y,z⟩ := t
  simp only [distance, edge, gap, rename, Equiv.prodCongr_apply, Prod.map, Fin.revPerm_apply, Fin.rev]
  omega

theorem sum_gap (m : ℕ) (_hm : 3 ≤ m) (r : Fin m ≃ Fin m) :
    4 * (∑ t ∈ triples m, gap (r t.1).val (r t.2.1).val (r t.2.2).val) =
      (m+1)*(triples m).card := by
  have h := Finset.sum_const_nat (s := triples m) (fun t _ => four_lengths t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    rename_sum edge, rename_sum distance, edge_sum] at h
  change 4 * (∑ t ∈ triples m, distance (rename r t)) = _
  rw [rename_sum, Nat.mul_comm (m+1)]
  omega

end PlaneSum

namespace PlaneSum

open WardMin PlaneWard

variable {m n : ℕ}

def Ranks (z : Fin m → ℤ) (H : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin m), ∀ i j, i ≠ j →
    padicValInt p (z i - z j) = min (r i).val (r j).val * H.factorization p

theorem ranks_of_configuration [Fact n.Prime] (hn : 7 ≤ n) {x : ZMod n → ℤ}
    (hx : Configuration n x) :
    ∃ z : Fin (n/2) → ℤ, Function.Injective z ∧ ∃ H : ℕ, 0 < H ∧
      (∏ p ∈ primeSet n, p) ∣ H ∧ Ranks z H := by
  obtain ⟨hne,hs,ha⟩ := hx
  have hv : (1 : ZMod n) ≠ 0 := one_ne_zero
  obtain ⟨H,hH,hdv,he⟩ := global_scale hn hne hs ha hv
  refine ⟨slices x 1,slices_inj hn hne hv,H,hH,hdv,?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu,d,hd⟩ := ha p hp
  obtain ⟨r,hr⟩ := reindex hn hne hs hu hv
  refine ⟨r,?_⟩
  have eval (i j : Fin (n/2)) (h : i < j) :
      padicValInt p (slices x u i - slices x u j) = min i.val j.val * d := by
    rw [min_eq_left (Fin.le_iff_val_le_val.mp h.le)]
    simpa only [slices,Nat.add_sub_cancel] using
      hd (i.val+1) (j.val+1) (by omega) (Nat.succ_lt_succ h) (upper_half hn j)
  intro i j h
  rw [← hr,← hr, scale_step hn hne hs hu hd hv he]
  rcases lt_or_gt_of_ne (r.injective.ne h) with h | h
  · exact eval _ _ h
  · rw [← neg_sub (slices x u (r j)),min_comm]
    simpa only [padicValInt,Int.natAbs_neg] using eval _ _ h

abbrev Index (m : ℕ) := Fin m × Fin m × Fin m

def weight (r : Equiv.Perm (Fin m)) (t : Index m) :=
  gap (r t.1).val (r t.2.1).val (r t.2.2).val

theorem weight_pos (r : Equiv.Perm (Fin m)) {t : Index m} (ht : t ∈ triples m) :
    0 < weight r t := by
  obtain ⟨h1,h2,h3⟩ := (Finset.mem_filter.mp ht).2
  have hi := r.injective.ne h1
  have hj := r.injective.ne h2
  have hk := r.injective.ne h3
  unfold weight gap
  omega

theorem factors {z : Fin m → ℤ} (hin : Function.Injective z) {H : ℕ} (hr : Ranks z H) :
    ∃ a b : Index m → ℕ, (∀ t ∈ triples m, 0 < a t ∧ 0 < b t ∧ Nat.Coprime (a t) (b t)) ∧
      ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin m), ∀ t ∈ triples m,
        (a t * b t * (a t + b t)).factorization p = weight r t * H.factorization p := by
  classical
  have ht (t : Index m) : ∃ a b : ℕ, t ∈ triples m → 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      ∀ p : ℕ, p.Prime → (a*b*(a+b)).factorization p =
        padicValInt p (z t.1 - z t.2.1) + padicValInt p (z t.2.1 - z t.2.2) +
        padicValInt p (z t.1 - z t.2.2) - 3 * min (min (padicValInt p (z t.1 - z t.2.1))
          (padicValInt p (z t.2.1 - z t.2.2))) (padicValInt p (z t.1 - z t.2.2)) := by
    by_cases h : t ∈ triples m
    · obtain ⟨h1,h2,h3⟩ := (Finset.mem_filter.mp h).2
      obtain ⟨a,b,e⟩ := triple _ _ _ (hin.ne h1) (hin.ne h2) (hin.ne h3)
      exact ⟨a,b,fun _ => e⟩
    · exact ⟨0,0,fun k => (h k).elim⟩
  choose a b hab using ht
  refine ⟨a,b,fun t h => ⟨(hab t h).1,(hab t h).2.1,(hab t h).2.2.1⟩,?_⟩
  intro p hp
  obtain ⟨r,he⟩ := hr p hp
  refine ⟨r,?_⟩
  intro t h
  obtain ⟨h1,h2,h3⟩ := (Finset.mem_filter.mp h).2
  rw [(hab t h).2.2.2 p hp,he _ _ h1,he _ _ h2,he _ _ h3]
  have mm (a b c : ℕ) : min (a*c) (b*c) = min a b * c :=
    (monotone_nat_of_le_succ (f := fun t => t*c) fun t => Nat.mul_le_mul_right c
      (Nat.le_succ _)).map_min.symm
  rw [mm,mm,← add_mul,← add_mul,← mul_assoc,← Nat.sub_mul]
  unfold weight gap
  congr 1
  omega

theorem prod_identity (hm : 3 ≤ m) (v : Index m → ℕ) (hv : ∀ t ∈ triples m, v t ≠ 0)
    {H : ℕ} (hH : 0 < H)
    (he : ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin m), ∀ t ∈ triples m,
      (v t).factorization p = weight r t * H.factorization p) :
    (∏ t ∈ triples m, v t)^4 = H^((m+1)*(triples m).card) := by
  apply Nat.eq_of_factorization_eq (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr hv))
    (pow_ne_zero _ hH.ne')
  intro p
  by_cases hp : p.Prime
  · obtain ⟨r,hr⟩ := he p hp
    rw [Nat.factorization_pow, Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,Nat.factorization_prod_apply hv,
      Finset.sum_congr rfl hr,← Finset.sum_mul,← mul_assoc]
    exact congrArg (· * H.factorization p) (sum_gap m hm r)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem total_bound (v : Index m → ℕ)
    {H C : ℕ} (he : (∏ t ∈ triples m, v t)^4 = H^((m+1)*(triples m).card))
    (hC : ∀ t ∈ triples m, 4 * v t ≤ C^3)
    (ht : (triples m).Nonempty) : 4^4 * H^(m+1) ≤ C^12 := by
  have hi : (∏ t ∈ triples m, 4 * v t) ≤ ∏ _t ∈ triples m, C^3 :=
    Finset.prod_le_prod hC
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const] at hi
  have hu := Nat.pow_le_pow_left hi 4
  rw [mul_pow,he,← pow_mul,← pow_mul,← pow_mul,← mul_assoc 3] at hu
  apply (Nat.pow_le_pow_iff_left (Finset.card_pos.mpr ht).ne').mp
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,mul_comm 4,show 12*(triples m).card =
    3*(triples m).card*4 by ring]
  exact hu

theorem support (hr : ℕ) (h : hr > 0) (H B : ℕ) (hn : H ≠ 0) (hb : B ≠ 0)
    (p : ℕ) (hp : p.Prime) (he : B.factorization p = hr * H.factorization p) :
    p ∣ B ↔ p ∣ H := by
  constructor
  · intro hd
    by_contra he'
    have := hp.factorization_pos_of_dvd hb hd
    rw [he,Nat.factorization_eq_zero_of_not_dvd he',mul_zero] at this
    exact Nat.lt_irrefl _ this
  · intro hd
    by_contra he'
    have := Nat.mul_pos h (hp.factorization_pos_of_dvd hn hd)
    rw [←he,Nat.factorization_eq_zero_of_not_dvd he'] at this
    exact Nat.lt_irrefl _ this

def Certificate (n : ℕ) : Prop :=
  ∃ a b H : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ 0 < H ∧ (∏ p ∈ primeSet n, p) ∣ H ∧
    (∀ p : ℕ, p.Prime → (p ∣ a*b*(a+b) ↔ p ∣ H)) ∧ 4^4 * H^(n/2+1) ≤ (a+b)^12

theorem certificate {x : ZMod n → ℤ} [Fact n.Prime] (hn : 7 ≤ n) (hx : Configuration n x) :
    Certificate n := by
  classical
  obtain ⟨z,hz,H,hH,hd,hr⟩ := ranks_of_configuration hn hx
  obtain ⟨a,b,hab,he⟩ := factors hz hr
  let m := n/2
  have hm : 3 ≤ m := by unfold m; omega
  have ht : (triples m).Nonempty := by
    refine ⟨(⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩),?_⟩
    simp [triples,Fin.ext_iff]
  obtain ⟨i,him,hmax⟩ := Finset.exists_max_image (triples m) (fun t => a t + b t) ht
  let v (t : Index m) := a t * b t * (a t + b t)
  have hv (t) (h : t ∈ triples m) : v t ≠ 0 := by
    obtain ⟨ha,hb,_⟩ := hab t h
    unfold v
    positivity
  obtain ⟨ha,hb,hcp⟩ := hab i him
  refine ⟨a i,b i,H,ha,hb,hcp,hH,hd,?_,?_⟩
  · intro p hp
    obtain ⟨r,he'⟩ := he p hp
    exact support _ (weight_pos r him) H _ hH.ne' (hv i him) p hp (he' i him)
  · refine total_bound v (prod_identity hm v hv hH he) ?_ ht
    intro t h
    refine le_trans ?_ (Nat.pow_le_pow_left (hmax t h) 3)
    change 4 * (a t * b t * (a t + b t)) ≤ (a t + b t)^3
    have sq : 4*(a t*b t) ≤ (a t+b t)^2 := by
      zify
      nlinarith [sq_nonneg ((a t : ℤ) - b t)]
    rw [← mul_assoc, pow_succ]
    exact Nat.mul_le_mul_right _ sq

theorem of_point [Fact n.Prime] (hn : 7 ≤ n) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (ho : addOrderOf P = n) : Certificate n := by
  obtain ⟨_,hx⟩ := configuration hn E P ho
  exact certificate hn hx

end PlaneSum

namespace PlaneSum
open WardMin

/-- An upper estimate for the height of a primitive solution of a+b=c
in terms of any positive integer covering its prime factors. -/
def HeightEstimate (k : ℕ) : Prop :=
  ∀ a b H : ℕ, 0 < a → 0 < b → a.Coprime b → 2^50 ≤ H →
    (∀ p : ℕ, p.Prime → p ∣ a*b*(a+b) → p ∣ H) → a+b ≤ H^k

theorem bound_of_certificate {k n : ℕ} (h : HeightEstimate k) (hn : 286 ≤ n)
    (hc : Certificate n) : n / 2 + 1 < 12 * k := by
  obtain ⟨a,b,H,ha,hb,hab,hH,hd,hp,he⟩ := hc
  let S : Finset ℕ := {43,47,53,59,61,67,71,73,79,83}
  have hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 83 := by decide +kernel
  have sz : 2^50 ≤ ∏ p ∈ S, p := by decide +kernel
  have sub : S ⊆ primeSet n := by
    intro p hv
    obtain ⟨pp,pl⟩ := hs p hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pp,by omega⟩
  have hv : (∏ p ∈ S, p) ∣ H := dvd_trans
    (Finset.prod_dvd_prod_of_subset S (primeSet n) (fun p => p) sub) hd
  have hH1 : 2^50 ≤ H := sz.trans (Nat.le_of_dvd hH hv)
  have hi := h a b H ha hb hab hH1 (fun p pp => (hp p pp).mp)
  have hu := he.trans (Nat.pow_le_pow_left hi 12)
  rw [← pow_mul,mul_comm k] at hu
  have hm := Nat.mul_lt_mul_of_pos_right (by decide +kernel : 1 < (4:ℕ)^4) (pow_pos hH (n/2+1))
  rw [one_mul] at hm
  have hg := hm.trans_le hu
  exact lt_of_not_ge fun hz => hg.not_ge (Nat.pow_le_pow_right hH hz)

theorem bound_of_height {k : ℕ} (h : HeightEstimate k) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (P : E.toAffine.Point) (hn : (addOrderOf P).Prime)
    (hg : 286 ≤ addOrderOf P) : addOrderOf P + 2 < 24 * k := by
  let _ : Fact (addOrderOf P).Prime := ⟨hn⟩
  have hi := bound_of_certificate h hg (of_point (by omega) E P rfl)
  omega

end PlaneSum

namespace PlaneWard
open WardMin FiveOrbit WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

private theorem product_aux (x a y b A B l r t : ℚ) (h : x ≠ a)
    (hx : y^2 = x^3 + A*x + B) (ha : b^2 = a^3 + A*a + B)
    (hp : (y-b)^2 = (x-a)^2*(r+x+a))
    (hm : (y+b)^2 = (x-a)^2*(l+x+a))
    (ht : (3*a^2+A)^2 = 4*b^2*(t+2*a)) :
    (l-a)*(x-a)^2*(r-a) = 4*b^2*(t-x) := by
  let v := 2*b^2 + (3*a^2+A)*(x-a)
  have ep : (x-a)^2*(r-a) = v - 2*y*b := by
    unfold v
    linear_combination hx - ha - hp
  have em : (x-a)^2*(l-a) = v + 2*y*b := by
    unfold v
    linear_combination hx - ha - hm
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr h))
  calc
    _ = ((x-a)^2*(l-a))*((x-a)^2*(r-a)) := by ring
    _ = (v+2*y*b)*(v-2*y*b) := by rw [ep,em]
    _ = _ := by
      unfold v
      linear_combination (x-a)^2 * ht - 4*b^2 * (hx - ha)

variable {n : ℕ} [Fact n.Prime] {E : WeierstrassCurve ℚ} [E.IsShortNF]
    (f : ZMod n →+ E.toAffine.Point)

theorem product_formula (hi : Function.Injective f) {i j : ZMod n} (h : Valid i j)
    (h2 : 2 • j ≠ 0) :
    diff f (i-j) j * (diff f i j)^2 * diff f (i+j) j =
      4 * (Y (f j))^2 * diff f (2 • j) i := by
  have p : f i ≠ 0 := fun e => h.1 (hi (e.trans (map_zero f).symm))
  have q : f j ≠ 0 := fun e => h.2.1 (hi (e.trans (map_zero f).symm))
  have q2 : 2 • f j ≠ 0 := by
    rw [←map_nsmul]
    exact fun e => h2 (hi (e.trans (map_zero f).symm))
  have hx := sub_ne_zero.mp (diff_ne f hi h)
  have ht := tangent q q2
  rw [← curve q] at ht
  unfold diff
  rw [map_add,map_sub,map_nsmul]
  exact product_aux _ _ _ _ E.a₄ E.a₆ _ _ _ hx (curve p) (curve q)
    (chord p q hx) (both p q hx) ht

def normalized (k : ℕ) := diff f k 1 / diff f 2 1

theorem recurrence (hi : Function.Injective f) (hd : diff f 2 1 ≠ 0)
    (h2 : (2 : ZMod n) ≠ 0) (i : ℕ) (hi1 : 1 ≤ i) (h : Valid (i : ZMod n) 1) :
    normalized f (i-1) * normalized f i ^ 2 * normalized f (i+1) =
      (4 * (Y (f 1))^2 / diff f 2 1 ^ 3) * (1 - normalized f i) := by
  have he := product_formula f hi h (by simpa [two_smul,one_add_one_eq_two] using h2)
  rw [two_smul,one_add_one_eq_two] at he
  have e : diff f 2 (i : ZMod n) = diff f 2 1 - diff f i 1 := by unfold diff; ring
  rw [e] at he
  unfold normalized
  rw [Nat.cast_sub hi1, Nat.cast_one, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination he

end
end PlaneWard
