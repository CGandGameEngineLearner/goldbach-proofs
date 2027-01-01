import Conjectures.LanglandsBridges.V4EquivariantClosedOrbitRealization


/- The lattice and coordinate checks do not assume a classification theorem. -/
namespace PinCheck
noncomputable section

abbrev Grid (r : ℕ) := Fin r → ℤ
def dot {r : ℕ} (x y : Grid r) : ℤ := ∑ i, x i * y i
variable {r : ℕ} {Γ : Type} [Group Γ]

theorem dot_r {x y : Grid r} (h : ∀ z, dot z x = dot z y) : x = y := by
  funext j
  simpa [dot, Pi.single_apply] using h (Pi.single j 1)

theorem dot_l {x y : Grid r} (h : ∀ z, dot x z = dot y z) : x = y := by
  funext j
  simpa [dot, Pi.single_apply] using h (Pi.single j 1)

theorem dot_sum {ι : Type} [Fintype ι] (x : Grid r) (y : ι → Grid r) :
    dot x (∑ i, y i) = ∑ i, dot x (y i) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

abbrev Sym (r : ℕ) := Grid r ≃ₗ[ℤ] Grid r

theorem dual_data (d c : Γ →* Sym r) (hf : Finite ↥d.range)
    (hp : ∀ g x y, dot (d g x) (c g y) = dot x y) :
    Finite ↥c.range ∧ (∀ g, d g = 1 ↔ c g = 1) := by
  classical
  have ker : ∀ g, d g = 1 ↔ c g = 1 := by
    intro g
    constructor
    · intro hd
      apply LinearEquiv.ext
      intro y
      apply dot_r
      intro x
      have hx := hp g x y
      rw [hd] at hx
      exact hx
    · intro hc
      apply LinearEquiv.ext
      intro x
      apply dot_l
      intro y
      have hx := hp g x y
      rw [hc] at hx
      exact hx
  refine ⟨?_, ker⟩
  let rep : ↥d.range → Γ := fun z => Classical.choose z.property
  have spec (z : ↥d.range) : d (rep z) = z.val := Classical.choose_spec z.property
  let onto : ↥d.range → ↥c.range := fun z => ⟨c (rep z), rep z, rfl⟩
  apply Finite.of_surjective onto
  rintro ⟨_, g, rfl⟩
  let x : ↥d.range := ⟨d g, g, rfl⟩
  refine ⟨x, Subtype.ext ?_⟩
  change c (rep x) = c g
  have hh : d (rep x) = d g := spec x
  have he := (ker (rep x * g⁻¹)).mp (by rw [map_mul, map_inv, hh, mul_inv_cancel])
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  exact he

theorem base_mem (D : Finset (Grid r × Grid r)) (d c : Γ →* Sym r)
    (hD : ∀ g x y, (d g x, c g y) ∈ D ↔ (x,y) ∈ D)
    (g : Γ) (x y : Grid r) :
    let B := D.filter fun u => ∀ z ∈ D, ∀ t ∈ D, u.1 ≠ z.1 + t.1
    (d g x,c g y) ∈ B ↔ (x,y) ∈ B := by
  classical
  simp only [Finset.mem_filter, hD]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h ⟨s,v⟩ hs ⟨t,w⟩ ht he
    apply h _ ((hD g s v).mpr hs) _ ((hD g t w).mpr ht)
    change x = s + t at he
    change d g x = d g s + d g t
    rw [he, map_add]
  · rintro h ⟨s,v⟩ hs ⟨t,w⟩ ht he
    apply h _ ((hD g⁻¹ s v).mpr hs) _ ((hD g⁻¹ t w).mpr ht)
    change d g x = s + t at he
    change x = d (g⁻¹) s + d (g⁻¹) t
    rw [← map_add, ← he, map_inv]
    exact ((d g).symm_apply_apply x).symm

theorem average (D : Finset (Grid r × Grid r)) (h : Grid r)
    (d c : Γ →* Sym r) (hf : Finite ↥c.range)
    (hreg : ∀ x ∈ D, dot x.1 h ≠ 0)
    (hp : ∀ g x y, dot (d g x) (c g y) = dot x y)
    (hs : ∀ g x y, ((d g x,c g y) ∈ D ↔ (x,y) ∈ D) ∧
      ((d g x,c g y) ∈ D.filter (fun u => 0 < dot u.1 h) ↔
        (x,y) ∈ D.filter (fun u => 0 < dot u.1 h))) :
    ∃ h₀ : Grid r, (∀ g, c g h₀ = h₀) ∧
      (∀ u ∈ D, dot u.1 h₀ ≠ 0 ∧
        (0 < dot u.1 h₀ ↔ u ∈ D.filter fun x => 0 < dot x.1 h)) := by
  classical
  let _ : Fintype ↥c.range := Fintype.ofFinite _
  let orbit : ↥c.range → Grid r := fun z => z.val h
  refine ⟨∑ z, orbit z, ?_, ?_⟩
  · intro g
    rw [map_sum]
    let v : ↥c.range := ⟨c g, g, rfl⟩
    exact Equiv.sum_comp (Equiv.mulLeft v) orbit
  · rintro ⟨x,y⟩ hxy
    change dot x _ ≠ 0 ∧ (0 < dot x _ ↔ (x,y) ∈ _)
    rw [dot_sum, Finset.mem_filter, and_iff_right hxy]
    have each (z : ↥c.range) :
        dot x (orbit z) ≠ 0 ∧ (0 < dot x (orbit z) ↔ 0 < dot x h) := by
      obtain ⟨_,g,rfl⟩ := z
      have h1 := (hs g⁻¹ x y).1.mpr hxy
      have h2 := (hs g⁻¹ x y).2
      simp only [Finset.mem_filter, hxy, h1, true_and] at h2
      have h3 := hp g (d (g⁻¹) x) h
      rw [map_inv] at h3
      change dot (d g ((d g).symm x)) (c g h) = _ at h3
      rw [LinearEquiv.apply_symm_apply] at h3
      change dot x (c g h) ≠ 0 ∧ (0 < dot x (c g h) ↔ 0 < dot x h)
      rw [h3]
      rw [map_inv] at h1 h2
      exact ⟨hreg _ h1, h2⟩
    by_cases he : 0 < dot x h
    · have hpos : 0 < ∑ z, dot x (orbit z) :=
        Finset.sum_pos (fun z _ => (each z).2.mpr he) Finset.univ_nonempty
      exact ⟨ne_of_gt hpos, iff_of_true hpos he⟩
    · have hneg : ∑ z, dot x (orbit z) < 0 :=
        Finset.sum_neg (fun z _ =>
          lt_of_le_of_ne (le_of_not_gt (mt (each z).2.mp he)) (each z).1)
          Finset.univ_nonempty
      exact ⟨ne_of_lt hneg, iff_of_false (not_lt_of_ge hneg.le) he⟩

/-- All conclusions of lines 70–77, in the original order. -/
theorem lattice : (by
  classical
  exact
    ∀ (Γ : Type) [Group Γ] (r : ℕ),
    let J := Fin r
    let X := J → ℤ
    let pair := fun a b : X => ∑ i, a i * b i
    ∀ (D : Finset (X × X)) (h : X) (d c : Γ →* (X ≃ₗ[ℤ] X)),
    let pos := D.filter fun u => 0 < pair u.1 h
    let base := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    Finite ↥(d.range) →
    (∀ x ∈ D, pair x.1 h ≠ 0) →
    (∀ g x y, pair (d g x) (c g y) = pair x y) →
    (∀ g x y, ((d g x,c g y) ∈ D ↔ (x,y) ∈ D) ∧
      ((d g x,c g y) ∈ pos ↔ (x,y) ∈ pos)) →
    Finite ↥(c.range) ∧ (∀ g, d g = 1 ↔ c g = 1) ∧
    (∀ g x y, (d g x,c g y) ∈ base ↔ (x,y) ∈ base) ∧
    (∃ h₀ : X, (∀ g, c g h₀ = h₀) ∧
      (∀ u ∈ D, pair u.1 h₀ ≠ 0 ∧ (0 < pair u.1 h₀ ↔ u ∈ pos)) ∧
      ∀ (m : ℕ) (w v : Fin m → X) (σ τ : Γ →* Equiv.Perm (Fin m)),
        (∀ g i, w (σ g i) = d g (w i)) → (∀ g i, v (τ g i) = c g (v i)) →
        (∀ g i, pair (w (σ g i)) h₀ = pair (w i) h₀) ∧
        (∀ g i j, pair (w (σ g i)) (v (τ g j)) = pair (w i) (v j)))) := by
  classical
  intro Γ inst r J X pair D h d c pos base hd hreg hp hs
  obtain ⟨hc, hk⟩ := dual_data d c hd hp
  obtain ⟨h₀, hi, hr⟩ := average D h d c hc hreg hp hs
  refine ⟨hc, hk, ?_, h₀, hi, hr, ?_⟩
  · intro g x y
    have hh := base_mem pos d c (fun t z w => (hs t z w).2) g x y
    simp only [base, Finset.mem_filter] at hh ⊢
    exact hh
  intro m w v σ τ hw hv
  constructor
  · intro g i
    rw [hw]
    have hx := hp g (w i) h₀
    rw [hi] at hx
    exact hx
  · intro g i j
    rw [hw, hv]
    exact hp g (w i) (v j)


end
end PinCheck
/- First-order verification using the verified Orbit4 coordinate model.
   The pinning definition is definitionally equal to the one in the task. -/
namespace PinnedJet
noncomputable section
open MvPolynomial Orbit4

variable {k : Type} [Field k] {n r : ℕ} {I : Type}
abbrev Xr (r : ℕ) := Fin r → ℤ
abbrev MP (k : Type) [Field k] (n : ℕ) := MvPolynomial (Idx n) k

def integral (G : Subgroup (Sq k n)ˣ) :=
  ∃ S : Set (MvPolynomial (Idx n) ℤ), ∀ x : (Sq k n)ˣ, (x ∈ G ↔
    ∀ f ∈ S, eval₂ (Int.castRingHom k) (point x) f = 0)

variable {G : Subgroup (Sq k n)ˣ} {w : Fin n → Xr r} {x : Xr r}

theorem reps {t : Sq k n} (ht : pinning G w x t)
    {P Q : MP k n} (heq : ∀ m : G, eval (point m.val) P = eval (point m.val) Q) :
    jet (base k n) (dir t) P = jet (base k n) (dir t) Q :=
  tangent_congr (ptan ht) P Q heq

theorem pin_sub {s t : Sq k n} (hs : pinning G w x s) (ht : pinning G w x t)
    (a : k) (hne : s - a • t ≠ 0) : pinning G w x (s - a • t) := by
  refine ⟨hne, ?_, ?_⟩
  · intro i j hij
    by_cases h : s i j = 0
    · apply ht.2.1 i j
      intro hz
      simp [h, hz] at hij
    exact hs.2.1 i j h
  · intro f hf
    let l := (jetL (base k n) f).comp (dirL k n)
    have h1 : l s = 0 := hs.2.2 f hf
    have h2 : l t = 0 := ht.2.2 f hf
    change l (s - a • t) = 0
    rw [map_sub, map_smul, h1, h2, smul_zero, sub_zero]

theorem map_values (τ : k ≃+* k) (x : I → k) (F : MvPolynomial I k) :
    eval (τ ∘ x) (MvPolynomial.map τ.toRingHom F) = τ (eval x F) := by
  rw [eval_map]
  exact (eval₂_comp τ.toRingHom x F).symm

theorem map_jet (τ : k ≃+* k) (b h : I → k) (F : MvPolynomial I k) :
    jet (τ ∘ b) (τ ∘ h) (MvPolynomial.map τ.toRingHom F) = τ (jet b h F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C, jet_C, jet_C, map_zero]
  | add p q hp hq => rw [map_add, jet_add, hp, hq, jet_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_X, jet_mul, map_values, jet_X, hp, eval_X, jet_mul, jet_X, eval_X]
    simp only [Function.comp_apply, map_add, map_mul]

def mapUnit (τ : k ≃+* k) : (Sq k n)ˣ →* (Sq k n)ˣ :=
  Units.map (τ.toRingHom.mapMatrix.toMonoidHom)

theorem unit_coord (τ : k ≃+* k) (m : (Sq k n)ˣ) :
    point (mapUnit τ m) = τ ∘ point m := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> rfl

theorem unit_mem (hG : integral G) (τ : k ≃+* k) {m : (Sq k n)ˣ} (hm : m ∈ G) :
    mapUnit τ m ∈ G := by
  obtain ⟨S,hS⟩ := hG
  apply (hS _).mpr
  intro f hf
  rw [unit_coord]
  have he : ∀ p : MvPolynomial (Idx n) ℤ,
      eval₂ (Int.castRingHom k) (τ ∘ point m) p =
        τ (eval₂ (Int.castRingHom k) (point m) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [eval₂_C,eval₂_C]; simp
    | add p q hp hq => rw [eval₂_add, eval₂_add, hp, hq, map_add]
    | mul_X p i hp => rw [eval₂_mul, eval₂_mul, hp, eval₂_X, eval₂_X, map_mul]; rfl
  rw [he, (hS m).mp hm f hf, map_zero]


theorem map_base (τ : k ≃+* k) : τ ∘ base k n = base k n := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [base,point,Matrix.one_apply, apply_ite τ]

theorem map_dir (τ : k ≃+* k) (t : Sq k n) :
    τ ∘ dir t = dir (t.map τ) := by
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [dir]

theorem pin_map (hG : integral G) (τ : k ≃+* k)
    {t : Sq k n} (ht : pinning G w x t) : pinning G w x (t.map τ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    apply ht.1
    ext i j
    have hc := congrArg (fun u : Sq k n => u i j) hz
    simpa using hc
  · intro i j hij
    exact ht.2.1 i j (by simpa using hij)
  · intro f hf
    have van : ∀ y ∈ G,
        eval (point y) (MvPolynomial.map τ.symm.toRingHom f) = 0 := by
      intro y hy
      have h := map_values τ.symm (point (mapUnit τ y)) f
      have hp : τ.symm ∘ point (mapUnit τ y) = point y := by
        rw [unit_coord]
        ext i
        simp
      rw [hp, hf _ (unit_mem hG τ hy), map_zero] at h
      exact h
    have hd := ht.2.2 _ van
    have h := map_jet τ.symm (base k n) (dir (t.map τ)) f
    have hu : τ.symm ∘ dir (t.map τ) = dir t := by
      rw [← map_dir]
      ext i
      simp
    rw [map_base,hu,hd] at h
    exact τ.symm.injective (h.symm.trans (map_zero τ.symm).symm)

theorem scale_pin {t : Sq k n} (ht : pinning G w x t)
    {a : k} (ha : a ≠ 0) : pinning G w x (a • t) := by
  have hne : a • t ≠ 0 := smul_ne_zero ha ht.1
  have he : t - (1-a) • t = a • t := by rw [sub_smul,one_smul,sub_sub_cancel]
  exact he ▸ pin_sub ht ht (1-a) (by rw [he]; exact hne)

open Classical in
def supp (t : Sq k n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => t ij.1 ij.2 ≠ 0)

theorem mem_supp (t : Sq k n) (i j : Fin n) : (i,j) ∈ supp t ↔ t i j ≠ 0 := by
  classical
  simp [supp]

/-- Minimal coordinate support replaces a hypothesis on the dimension of a root space. -/
theorem pin_invariant (hG : integral G) (τ : k ≃+* k)
    (hex : ∃ t, pinning G w x t) :
    ∃ t, pinning G w x t ∧ ∀ i j, τ (t i j) = t i j := by
  classical
  let P := fun m : ℕ => ∃ t, pinning G w x t ∧ (supp t).card = m
  have hp : ∃ m, P m := by
    obtain ⟨t,ht⟩ := hex
    exact ⟨_,t,ht,rfl⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec hp
  obtain ⟨i,j,hij⟩ : ∃ i j, t i j ≠ 0 := by
    by_contra! hh
    exact ht.1 (by ext i j; exact hh i j)
  let b := (t i j)⁻¹
  let u := b • t
  have hu : pinning G w x u := scale_pin ht (inv_ne_zero hij)
  have hu1 : u i j = 1 := by simp [u,b,hij]
  refine ⟨u, hu, ?_⟩
  suffices eq : u.map τ = u from fun i j => congrArg (fun y : Sq k n => y i j) eq
  by_contra hneq
  have hq : pinning G w x (u.map τ - (1:k) • u) :=
    pin_sub (pin_map hG τ hu) hu 1 (by rw [one_smul]; exact sub_ne_zero.mpr hneq)
  rw [one_smul] at hq
  have hle : supp (u.map τ - u) ⊆ (supp t).erase (i,j) := by
    rintro ⟨a,c⟩ hmem
    rw [mem_supp] at hmem
    rw [Finset.mem_erase, mem_supp]
    constructor
    · rintro h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [hu1] at hmem
    · intro hz
      simp [u,hz] at hmem
  have hlt := lt_of_le_of_lt (Finset.card_le_card hle)
    (Finset.card_erase_lt_of_mem ((mem_supp t i j).mpr hij))
  rw [he] at hlt
  exact (not_lt_of_ge (Nat.find_min' hp (show P (supp (u.map τ - u)).card from
    ⟨_,hq,rfl⟩))) hlt

theorem prime_pin [IsAlgClosed k] (hp : ringChar k ≠ 0) (hG : integral G)
    (hex : ∃ t, pinning G w x t) :
    ∃ t, pinning G w x t ∧ ∀ i j, ∃ b : ℤ, (b : k) = t i j := by
  let _ : NeZero (ringChar k) := ⟨hp⟩
  let _ : Fact (ringChar k).Prime := CharP.char_is_prime_of_pos k (ringChar k)
  obtain ⟨t, ht, he⟩ := pin_invariant hG (frobeniusEquiv k (ringChar k)) hex
  refine ⟨t, ht, ?_⟩
  intro i j
  apply (mem_bot_iff_intCast (ringChar k) k).mp
  apply (Subfield.mem_bot_iff_pow_eq_self k (ringChar k)).mpr
  exact he i j

/-- The frame conclusion for any collection of roots, including an empty one. -/
theorem frame [IsAlgClosed k] (Δ : Finset (Xr r))
    (hex : ∀ y ∈ Δ, ∃ t, pinning G w y t) :
    ∃ p : Xr r → Sq k n, (∀ y ∈ Δ, pinning G w y (p y)) ∧
      (ringChar k ≠ 0 → integral G → ∀ y ∈ Δ, ∀ i j, ∃ b : ℤ, (b:k) = p y i j) := by
  classical
  have aux (y : Xr r) : ∃ t, y ∈ Δ → pinning G w y t ∧
      (ringChar k ≠ 0 → integral G → ∀ i j, ∃ b : ℤ, (b:k) = t i j) := by
    by_cases hy : y ∈ Δ
    · by_cases hg : ringChar k ≠ 0 ∧ integral G
      · obtain ⟨t,h1,h2⟩ := prime_pin hg.1 hg.2 (hex y hy)
        exact ⟨t, fun _ => ⟨h1, fun _ _ => h2⟩⟩
      · obtain ⟨t,h1⟩ := hex y hy
        exact ⟨t, fun _ => ⟨h1, fun hp h' => (hg ⟨hp,h'⟩).elim⟩⟩
    exact ⟨0, fun h => (hy h).elim⟩
  choose p hs using aux
  exact ⟨p, fun y hy => (hs y hy).1, fun hp hi y hy => (hs y hy).2 hp hi⟩

end
end PinnedJet

/-! Abstract assembly of an action from uniquely specified individual lifts.
This lemma is conditional on the individual lifting theorem. -/
namespace PinnedAssembly

variable {Γ D H : Type} [Group Γ] [Group D] [Group H]

theorem finite_range (d : Γ →* D) (α : Γ →* H)
    (hd : Finite ↥(d.range))
    (h : ∀ g h, d g = d h → α g = α h) :
    Finite ↥(α.range) := by
  let _ := hd
  let s : α.range → Γ := fun u => (α.rangeRestrict_surjective u).choose
  have hs (u : α.range) : α.rangeRestrict (s u) = u :=
    (α.rangeRestrict_surjective u).choose_spec
  apply Finite.of_injective (fun u : α.range => d.rangeRestrict (s u))
  intro u v huv
  have hv : d (s u) = d (s v) := congrArg Subtype.val huv
  have he : α.rangeRestrict (s u) = α.rangeRestrict (s v) :=
    Subtype.ext (h _ _ hv)
  exact (hs u).symm.trans (he.trans (hs v))

theorem assemble (d : Γ →* D) (hd : Finite ↥(d.range))
    (P : D → H → Prop)
    (huniq : ∀ g : Γ, ∃! f : H, P (d g) f)
    (hcomp : ∀ (g h : Γ) (f t : H), P (d g) f → P (d h) t → P (d (g*h)) (f*t))
    (hdet : ∀ α : Γ →* H, (∀ g, P (d g) (α g)) →
      ∀ g h, α g = α h → d g = d h) :
    ∃ α : Γ →* H, (∀ g, P (d g) (α g)) ∧
      (∀ β : Γ →* H, (∀ g, P (d g) (β g)) → β = α) ∧
      Finite ↥(α.range) ∧ (∀ g : Γ, α g = 1 ↔ d g = 1) := by
  let f : Γ → H := fun g => (huniq g).choose
  have hf (g : Γ) : P (d g) (f g) := (huniq g).choose_spec.1
  have hsingle (g : Γ) (z : H) (hz : P (d g) z) : z = f g :=
    (huniq g).choose_spec.2 z hz
  have hmul (g h : Γ) : f (g*h) = f g * f h :=
    (hsingle _ _ (hcomp g h _ _ (hf g) (hf h))).symm
  have hone : f 1 = 1 := by
    have hh : f 1 * f 1 = f 1 * 1 := by rw [← hmul, one_mul, mul_one]
    exact mul_left_cancel hh
  let α : Γ →* H := { toFun := f, map_one' := hone, map_mul' := hmul }
  have hsame (g h : Γ) (e : d g = d h) : α g = α h :=
    hsingle h _ (e ▸ hf g : P (d h) (f g))
  refine ⟨α, hf, ?_, finite_range d α hd hsame, ?_⟩
  · intro β hβ
    exact DFunLike.ext _ _ (fun g => hsingle g _ (hβ g))
  · intro g
    constructor
    · intro hg
      exact (hdet α hf g 1 (hg.trans α.map_one.symm)).trans d.map_one
    · intro hg
      exact (hsame g 1 (hg.trans d.map_one.symm)).trans α.map_one

end PinnedAssembly

namespace PinnedAssembly

variable {Γ k : Type} [Group Γ] [Field k] [IsAlgClosed k] {r n : ℕ}

/-- Application of the abstract assembly lemma with the precise torus action
in the target. The pointwise lift predicate P is supplied by the caller. -/
theorem matrix_assemble
    (G : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) (w : Fin n → Fin r → ℤ)
    (a : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))) (ha : Finite ↥a.range)
    (hspan : ∀ x : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (htor : ∀ t : Fin r → kˣ, ∃ x ∈ G, x.val =
      Matrix.diagonal (fun i => (∏ j, t j ^ w i j).val))
    (P : ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) → MulAut G → Prop)
    (huniq : ∀ g : Γ, ∃! f : MulAut G, P (a g) f)
    (hcomp : ∀ (g h : Γ) (f s : MulAut G), P (a g) f → P (a h) s →
      P (a (g*h)) (f*s))
    (hlift : ∀ g (f : MulAut G), P (a g) f → ∀ (x : G) (t : Fin r → kˣ),
      x.val.val = Matrix.diagonal (fun i => (∏ j, t j ^ w i j).val) →
      (f x).val.val = Matrix.diagonal (fun i => (∏ j, t j ^ (a g⁻¹ (w i)) j).val)) :
    ∃ α : Γ →* MulAut G, (∀ g, P (a g) (α g)) ∧
      (∀ β : Γ →* MulAut G, (∀ g, P (a g) (β g)) → β = α) ∧
      Finite ↥(α.range) ∧ (∀ g : Γ, α g = 1 ↔ a g = 1) :=
  assemble a ha P huniq hcomp fun α hα =>
    Orbit4.d_eq G w α a hspan htor fun g => hlift g (α g) (hα g)

end PinnedAssembly


/-! A coordinate-polynomial descent lemma for dual pinned actions.
The argument works directly on points and does not assume a radical ideal theorem. -/

namespace PinnedDescent

open MvPolynomial

variable {k σ G : Type} [Field k]

/-- If every input and its output are simultaneously images under the same
endomorphism, then a polynomial representative with minimal support has
coefficients fixed by that endomorphism. -/
theorem fixed_representative (τ : k →+* k) (pt : G → σ → k) (h : G → k)
    (surj : ∀ x, ∃ y, pt x = τ ∘ pt y ∧ h x = τ (h y))
    (poly : ∃ p : MvPolynomial σ k, ∀ x, eval (pt x) p = h x) :
    ∃ p : MvPolynomial σ k, (∀ x, eval (pt x) p = h x) ∧
      ∀ d, τ (p.coeff d) = p.coeff d := by
  classical
  let Good := fun n : ℕ => ∃ p : MvPolynomial σ k,
    (∀ x, eval (pt x) p = h x) ∧ p.support.card = n
  have existsGood : ∃ n, Good n := by
    obtain ⟨p,hp⟩ := poly
    exact ⟨_,p,hp,rfl⟩
  obtain ⟨p,hp,hsize⟩ := Nat.find_spec existsGood
  refine ⟨p,hp,?_⟩
  intro d
  by_contra hne
  have hd : d ∈ p.support := by
    rw [mem_support_iff]
    intro hz
    exact hne (by rw [hz,map_zero])
  let r := MvPolynomial.map τ p - p
  have hzero : ∀ x, eval (pt x) r = 0 := by
    intro x
    obtain ⟨y,hy,hh⟩ := surj x
    unfold r
    rw [map_sub, hp x, hy, eval_map, ← eval₂_comp, hp y, hh, sub_self]
  have hr : r.coeff d ≠ 0 := by
    unfold r
    rw [coeff_sub, coeff_map]
    exact sub_ne_zero.mpr hne
  let q := p - C (p.coeff d / r.coeff d) * r
  have hq : ∀ x, eval (pt x) q = h x := by
    intro x
    unfold q
    rw [map_sub, map_mul, hzero x, mul_zero, sub_zero, hp x]
  have hsub : q.support ⊆ p.support.erase d := by
    intro m hm
    rw [Finset.mem_erase]
    constructor
    · intro heq
      subst m
      apply (mem_support_iff.mp hm)
      unfold q
      rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hr, sub_self]
    · by_contra hnot
      have hp0 := notMem_support_iff.mp hnot
      apply (mem_support_iff.mp hm)
      unfold q r
      simp only [coeff_sub, coeff_C_mul, coeff_map, hp0, map_zero, sub_self, mul_zero]
  have hmin := Nat.find_min' existsGood (show Good q.support.card from ⟨q,hq,rfl⟩)
  have hlt := lt_of_le_of_lt (Finset.card_le_card hsub)
    (Finset.card_erase_lt_of_mem hd)
  exact (not_lt_of_ge hmin) (hsize ▸ hlt)

/-- Characteristic-p descent of a polynomial function to integer coefficients. -/
theorem integer_representative (p : ℕ) [Fact p.Prime] [CharP k p]
    (pt : G → σ → k) (h : G → k)
    (surj : ∀ x, ∃ y, pt x = frobenius k p ∘ pt y ∧ h x = h y ^ p)
    (poly : ∃ f : MvPolynomial σ k, ∀ x, eval (pt x) f = h x) :
    ∃ Q : MvPolynomial σ ℤ, ∀ x,
      eval₂ (Int.castRingHom k) (pt x) Q = h x := by
  classical
  obtain ⟨f,hf,hfix⟩ := fixed_representative (frobenius k p) pt h surj poly
  have hcoeff : ∀ d, ∃ z : ℤ, (z : k) = f.coeff d := fun d =>
    (mem_bot_iff_intCast p k).mp ((Subfield.mem_bot_iff_pow_eq_self k p).mpr (hfix d))
  choose b hb using hcoeff
  let Q : MvPolynomial σ ℤ := ∑ d ∈ f.support, monomial d (b d)
  have hm : MvPolynomial.map (Int.castRingHom k) Q = f := by
    unfold Q
    rw [map_sum]
    simp only [map_monomial, Int.coe_castRingHom, hb]
    exact support_sum_monomial_coeff f
  refine ⟨Q,fun x => ?_⟩
  rw [← eval_map, hm, hf]


/-- First-order polynomial evaluation at a base point and a specified direction. -/
noncomputable def jet (u v : σ → k) (f : MvPolynomial σ k) :=
  (eval₂ (Polynomial.C : k →+* Polynomial k)
    (fun j => Polynomial.C (u j) + Polynomial.X * Polynomial.C (v j)) f).coeff 1

theorem jet_map_fixed (τ : k →+* k) (u v : σ → k) (f : MvPolynomial σ k)
    (hu : ∀ j, τ (u j) = u j) (hv : ∀ j, τ (v j) = v j) :
    jet u v (MvPolynomial.map τ f) = τ (jet u v f) := by
  let ρ := Polynomial.mapRingHom τ
  let t : σ → Polynomial k := fun j =>
    Polynomial.C (u j) + Polynomial.X * Polynomial.C (v j)
  have ht : (fun i => ρ (t i)) = t := by
    funext i
    change Polynomial.map τ (t i) = _
    unfold t
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C, hu, hv]
  have hmap : eval₂ Polynomial.C t (MvPolynomial.map τ f) =
      ρ (eval₂ Polynomial.C t f) := by
    rw [eval₂_map, hom_eval₂ f Polynomial.C ρ t, ht]
    rw [show ρ.comp Polynomial.C = Polynomial.C.comp τ from Polynomial.mapRingHom_comp_C τ]
  change (eval₂ Polynomial.C t (MvPolynomial.map τ f)).coeff 1 =
    τ ((eval₂ Polynomial.C t f).coeff 1)
  rw [hmap]
  exact Polynomial.coeff_map τ 1

section Lift

variable {Γ B : Type} [Group Γ] [Group G]

/-- B indexes a root and an output matrix entry. The base point, direction,
output coordinate and target tangent entry are given separately. -/
def specifies (pt : G → σ → k) (torus : Γ → MulAut G → Prop)
    (v : B → σ → k) (j : B → σ) (target : Γ → B → k)
    (α : Γ →* MulAut G) : Prop :=
  (∀ g, torus g (α g)) ∧
  ∃ F : Γ → σ → MvPolynomial σ k,
    (∀ g x i, eval (pt x) (F g i) = pt (α g x) i) ∧
    ∀ g b, jet (pt 1) (v b) (F g (j b)) = target g b

/-- Descent of a unique pinned lift. The only inputs about Frobenius on the
group are coordinatewise action and stability of the torus prescription. -/
theorem descend_lift (p : ℕ) [Fact p.Prime] [CharP k p]
    (pt : G → σ → k) (torus : Γ → MulAut G → Prop)
    (v : B → σ → k) (j : B → σ) (target : Γ → B → k)
    (α : Γ →* MulAut G)
    (lift : specifies pt torus v j target α)
    (unique : ∀ β, specifies pt torus v j target β → β = α)
    (s : MulAut G)
    (hs : ∀ x, pt (s x) = frobenius k p ∘ pt x)
    (ht : ∀ g f, torus g f → torus g (s * f * s⁻¹))
    (hv : ∀ b i, frobenius k p (v b i) = v b i)
    (hz : ∀ g b, frobenius k p (target g b) = target g b) :
    ∃ Q : Γ → σ → MvPolynomial σ ℤ,
      ∀ g x i, eval₂ (Int.castRingHom k) (pt x) (Q g i) = pt (α g x) i := by
  classical
  obtain ⟨htorus,F,hF,hjet⟩ := lift
  let τ := frobenius k p
  let β : Γ →* MulAut G := (MulAut.conj s).toMonoidHom.comp α
  have hb : ∀ g, β g = s * α g * s⁻¹ := fun g => MulAut.conj_apply s (α g)
  have hu : ∀ i, τ (pt 1 i) = pt 1 i := by
    intro i
    have h := congrFun (hs 1) i
    rw [map_one] at h
    exact h.symm
  have hβ : specifies pt torus v j target β := by
    refine ⟨fun g => (hb g).symm ▸ ht g _ (htorus g),
      (fun g i => MvPolynomial.map τ (F g i)), ?_, ?_⟩
    · intro g x i
      obtain ⟨y,rfl⟩ := s.surjective x
      change eval (pt (s y)) (MvPolynomial.map τ (F g i)) = pt (β g (s y)) i
      rw [hb, MulAut.mul_apply, MulAut.inv_apply_self, MulAut.mul_apply, hs, hs, eval_map]
      change eval₂ τ (τ ∘ pt y) (F g i) = τ (pt (α g y) i)
      rw [← eval₂_comp, hF]
    · intro g b
      rw [jet_map_fixed τ (pt 1) (v b) _ hu (hv b), hjet]
      exact hz g b
  have heq := unique β hβ
  have comm (g : Γ) (x : G) : α g (s x) = s (α g x) := by
    calc
      _ = β g (s x) := by rw [heq]
      _ = _ := by rw [hb, MulAut.mul_apply, MulAut.inv_apply_self, MulAut.mul_apply]
  have each (g : Γ) (i : σ) : ∃ q : MvPolynomial σ ℤ,
      ∀ x, eval₂ (Int.castRingHom k) (pt x) q = pt (α g x) i := by
    apply integer_representative p pt (fun x => pt (α g x) i)
    · intro x
      obtain ⟨y,rfl⟩ := s.surjective x
      refine ⟨y,hs y,?_⟩
      rw [comm g y, hs]
      rfl
    · exact ⟨F g i, fun x => hF g x i⟩
  choose Q hQ using each
  exact ⟨Q,fun g x i => hQ g i x⟩

end Lift


section MatrixForm
variable {n r : ℕ} {Γ : Type} [Group Γ]

abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Z (n : ℕ) := Bool × Fin n × Fin n
abbrev L (r : ℕ) := Fin r → ℤ

noncomputable def coord (x y : M k n) (i : Z n) :=
  if i.1 then x i.2.1 i.2.2 else y i.2.1 i.2.2

noncomputable def points (x : (M k n)ˣ) := coord x.val x.inv

def integral (H : Subgroup (M k n)ˣ) :=
  ∃ S : Set (MvPolynomial (Z n) ℤ), ∀ x : (M k n)ˣ, (x ∈ H ↔
    ∀ f ∈ S, eval₂ (Int.castRingHom k) (points x) f = 0)

noncomputable def tor (w : Fin n → L r) (t : Fin r → kˣ) : M k n :=
  Matrix.diagonal fun i => (∏ j, t j ^ (w i j)).val

theorem matrix_equiv (σ : k ≃+* k) (H : Subgroup (M k n)ˣ) (hH : integral H) :
    ∃ s : MulAut H, ∀ x : H, points (s x).val = σ ∘ points x.val := by
  obtain ⟨S,he⟩ := hH
  let E : (M k n)ˣ ≃* (M k n)ˣ := Matrix.GeneralLinearGroup.mapEquiv (Fin n) σ
  have hE (x : (M k n)ˣ) : points (E x) = σ ∘ points x := by
    funext i
    unfold points coord
    rw [Function.comp_apply, apply_ite σ]
    rfl
  have hf (x : (M k n)ˣ) (f : MvPolynomial (Z n) ℤ) :
      eval₂ (Int.castRingHom k) (points (E x)) f =
        σ (eval₂ (Int.castRingHom k) (points x) f) := by
    rw [hE]
    change eval₂ _ _ _ = σ.toRingHom (eval₂ _ _ _)
    rw [hom_eval₂]
    have hcoe : σ.toRingHom.comp (Int.castRingHom k) = Int.castRingHom k :=
      Subsingleton.elim _ _
    rw [hcoe]
    rfl
  have heq (x : (M k n)ˣ) : E x ∈ H ↔ x ∈ H := by
    rw [he, he]
    simp only [hf, map_eq_zero]
  let s : MulAut H := {
    toFun := fun x => ⟨E x.val, (heq x.val).mpr x.property⟩
    invFun := fun x => ⟨E.symm x.val, (heq _).mp (by rw [E.apply_symm_apply]; exact x.property)⟩
    left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (E.apply_symm_apply x.val)
    map_mul' := fun x y => Subtype.ext (E.map_mul x.val y.val) }
  exact ⟨s,fun x => hE x.val⟩

theorem tor_entry (σ : k ≃+* k) (w : Fin n → L r) (t : Fin r → kˣ) (i j : Fin n) :
    σ (tor w t i j) = tor w (fun l => Units.mapEquiv σ.toMulEquiv (t l)) i j := by
  simp only [tor, Matrix.diagonal_apply, apply_ite σ, map_zero]
  congr 1
  change ((Units.mapEquiv σ.toMulEquiv) (∏ l, t l ^ w i l)).val = _
  rw [map_prod]
  simp only [map_zpow]

def torus_rule (H : Subgroup (M k n)ˣ) (w : Fin n → L r)
    (a : Γ →* (L r ≃ₗ[ℤ] L r)) (g : Γ) (b : MulAut H) :=
  ∀ (x : H) (t : Fin r → kˣ), x.val.val = tor w t →
    (b x).val.val = tor (fun i => a g⁻¹ (w i)) t

theorem torus_stable (σ : k ≃+* k) (H : Subgroup (M k n)ˣ)
    (w : Fin n → L r) (a : Γ →* (L r ≃ₗ[ℤ] L r))
    (s : MulAut H) (hs : ∀ x, points (s x).val = σ ∘ points x.val)
    (g : Γ) (b : MulAut H) (hb : torus_rule H w a g b) :
    torus_rule H w a g (s * b * s⁻¹) := by
  have hm (x : H) (i j : Fin n) : (s x).val.val i j = σ (x.val.val i j) :=
    congrFun (hs x) (true,i,j)
  intro x t hx
  let u := fun j => (Units.mapEquiv σ.toMulEquiv).symm (t j)
  have he : (fun j => Units.mapEquiv σ.toMulEquiv (u j)) = t :=
    funext fun j => MulEquiv.apply_symm_apply _ _
  have hpre : (s⁻¹ x).val.val = tor w u := by
    ext i j
    apply σ.injective
    rw [← hm, MulAut.apply_inv_self, hx, tor_entry, he]
  ext i j
  rw [MulAut.mul_apply, MulAut.mul_apply, hm, hb _ u hpre, tor_entry, he]


def liftPin (H : Subgroup (M k n)ˣ) (w : Fin n → L r) (Δ : Finset (L r))
    (a : Γ →* (L r ≃ₗ[ℤ] L r)) (p : L r → M k n) (α : Γ →* MulAut H) :=
  (∀ g, torus_rule H w a g (α g)) ∧
  ∃ F : Γ → Z n → MvPolynomial (Z n) k,
    (∀ g (x : H) j, eval (points x.val) (F g j) = points (α g x).val j) ∧
    ∀ g, ∀ x ∈ Δ, ∀ i j,
      jet (coord 1 1) (coord (p x) (-p x)) (F g (true,i,j)) = p (a g x) i j

/-- In the matrix formulation of the problem, uniqueness of a lift implies
its integer-polynomial realizability for every frame over the prime field. -/
theorem matrix_descent [IsAlgClosed k] (H : Subgroup (M k n)ˣ)
    (w : Fin n → L r) (Δ : Finset (L r)) (a : Γ →* (L r ≃ₗ[ℤ] L r))
    (p : L r → M k n) (α : Γ →* MulAut H)
    (hΔ : ∀ g, ∀ x ∈ Δ, a g x ∈ Δ)
    (hl : liftPin H w Δ a p α)
    (hu : ∀ β, liftPin H w Δ a p β → β = α)
    (hc : ringChar k ≠ 0) (hi : integral H)
    (hp : ∀ x ∈ Δ, ∀ i j, ∃ b : ℤ, (b : k) = p x i j) :
    ∃ Q : Γ → Z n → MvPolynomial (Z n) ℤ, ∀ g (x : H) j,
      eval₂ (Int.castRingHom k) (points x.val) (Q g j) = points (α g x).val j := by
  let ℓ := ringChar k
  let _ : Fact ℓ.Prime := ⟨(CharP.char_is_prime_or_zero k ℓ).resolve_right hc⟩
  let σ₀ := frobeniusEquiv k ℓ
  obtain ⟨s,hs⟩ := matrix_equiv σ₀ H hi
  let B := ↥Δ × Fin n × Fin n
  let v := fun b : B => coord (p b.1.val) (-p b.1.val)
  let j := fun b : B => (true, b.2.1, b.2.2)
  let z := fun (g : Γ) (b : B) => p (a g b.1.val) b.2.1 b.2.2
  let pt : H → Z n → k := fun x => points x.val
  have heq (β : Γ →* MulAut H) : liftPin H w Δ a p β ↔
      specifies pt (torus_rule H w a) v j z β := by
    constructor
    · rintro ⟨h,F,hF,hj⟩
      exact ⟨h,F,hF,fun g b => hj g b.1.val b.1.property b.2.1 b.2.2⟩
    · rintro ⟨h,F,hF,hj⟩
      exact ⟨h,F,hF,fun g x hx i k' => hj g (⟨x,hx⟩,i,k')⟩
  have hfix (x : L r) (hx : x ∈ Δ) (i j' : Fin n) :
      frobenius k ℓ (p x i j') = p x i j' := by
    obtain ⟨b,hb⟩ := hp x hx i j'
    rw [← hb, map_intCast]
  refine descend_lift ℓ pt (torus_rule H w a) v j z α ((heq α).mp hl)
    (fun β hβ => hu β ((heq β).mpr hβ)) s hs (torus_stable σ₀ H w a s hs) ?_ ?_
  · intro b i
    unfold v coord
    split
    · exact hfix _ b.1.property _ _
    · rw [Matrix.neg_apply, map_neg, hfix _ b.1.property]
  · exact fun g b => hfix _ (hΔ g _ b.1.property) _ _

end MatrixForm

end PinnedDescent




namespace PinBundle
open MvPolynomial Orbit4 PinnedJet
noncomputable section

variable {k Γ : Type} [Field k] [Group Γ] {n r : ℕ}
abbrev LAut (r : ℕ) := Xr r ≃ₗ[ℤ] Xr r
variable {G : Subgroup (Sq k n)ˣ}
def tor (w : Fin n → Xr r) (t : Fin r → kˣ) :=
  Matrix.diagonal fun i => (∏ j, t j ^ w i j).val

def pushT (B : LAut r) (t : Fin r → kˣ) : Fin r → kˣ :=
  fun i => ∏ j, t j ^ (B (Pi.single i 1)) j

theorem push_char (B : LAut r) (t : Fin r → kˣ) (x : Xr r) :
    (∏ i, pushT B t i ^ x i) = ∏ j, t j ^ (B x) j := by
  classical
  have h (j : Fin r) : (B x) j = ∑ i, (B (Pi.single i 1)) j * x i := by
    have hx : ∑ i, x i • (Pi.single i (1:ℤ) : Xr r) = x := by
      funext a
      simp [Finset.sum_apply, Pi.single_apply]
    have hh := congrArg (fun y : Xr r => B y j) hx
    change B _ j = B x j at hh
    rw [← hh, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [pushT, ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [h]
  have prod_sum (s : Finset (Fin r)) (a : Fin r → ℤ) :
      ∏ i ∈ s, t j ^ a i = t j ^ (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  exact prod_sum _ _

theorem push_tor (w : Fin n → Xr r) (B : LAut r) (t : Fin r → kˣ) :
    tor w (pushT B t) = tor (fun i => B (w i)) t := by
  unfold tor
  simp only [push_char]

def Transforms (w : Fin n → Xr r) (Δ : Finset (Xr r))
    (p : Xr r → Sq k n) (B : LAut r) (e : MulAut G) :=
  (∀ (m : G) (t : Fin r → kˣ), m.val.val = tor w t →
      (e m).val.val = tor (fun i => B⁻¹ (w i)) t) ∧
  ∃ P : Idx n → MP k n,
    (∀ (m : G) j, eval (point m.val) (P j) = point (e m).val j) ∧
    ∀ x ∈ Δ, ∀ i j, jet (base k n) (dir (p x)) (P (true,i,j)) = p (B x) i j

def Lift (w : Fin n → Xr r) (Δ : Finset (Xr r))
    (p : Xr r → Sq k n) (B : LAut r) (e : MulAut G) :=
  Transforms w Δ p B e ∧ Transforms w Δ p B⁻¹ e⁻¹

variable {w : Fin n → Xr r} {Δ : Finset (Xr r)} {p : Xr r → Sq k n}

theorem transform_mul (hpin : ∀ x ∈ Δ, pinning G w x (p x))
    {B C : LAut r} {e f : MulAut G}
    (hc : ∀ x ∈ Δ, C x ∈ Δ)
    (he : Transforms w Δ p B e) (hf : Transforms w Δ p C f) :
    Transforms w Δ p (B*C) (e*f) := by
  obtain ⟨heT,P,hP,hp⟩ := he
  obtain ⟨hfT,Q,hQ,hq⟩ := hf
  constructor
  · intro m t hm
    have H := heT (f m) (pushT C⁻¹ t) (by rw [push_tor]; exact hfT m t hm)
    rw [push_tor] at H
    rw [mul_inv_rev]
    exact H
  refine ⟨fun j => bind₁ Q (P j), ?_, ?_⟩
  · intro m j
    rw [eval_bind]
    simp only [hQ]
    exact hP _ _
  intro x hx i j
  have tangentQ := tangent_map f Q (fun j m => hQ m j) (ptan (hpin x hx))
  have hQD : (fun u => jet (base k n) (dir (p x)) (Q u)) = dir (p (C x)) := by
    have hv := vector_dir tangentQ
    have hm : mat (jet (base k n) (dir (p x)) ∘ Q) true = p (C x) := by
      ext i j
      exact hq x hx i j
    change jet (base k n) (dir (p x)) ∘ Q = _
    exact hv.trans (congrArg dir hm)
  have hQB : (fun u => eval (base k n) (Q u)) = base k n := by
    funext u
    have hh := hQ 1 u
    rw [map_one] at hh
    exact hh
  rw [jet_bind,hQD,hQB]
  exact hp _ (hc x hx) i j

theorem lift_mul (hpin : ∀ x ∈ Δ, pinning G w x (p x))
    {B C : LAut r} {e f : MulAut G} (hb : ∀ x ∈ Δ, B⁻¹ x ∈ Δ)
    (hc : ∀ x ∈ Δ, C x ∈ Δ) (he : Lift w Δ p B e) (hf : Lift w Δ p C f) :
    Lift w Δ p (B*C) (e*f) := by
  refine ⟨transform_mul hpin hc he.1 hf.1, ?_⟩
  rw [mul_inv_rev,mul_inv_rev]
  exact transform_mul hpin hb hf.2 he.2

theorem lift_action_iff (a : Γ →* LAut r) (α : Γ →* MulAut G) :
    (∀ g, Lift w Δ p (a g) (α g)) ↔ PinnedDescent.liftPin G w Δ a p α := by
  classical
  constructor
  · intro h
    have hT (g : Γ) : PinnedDescent.torus_rule G w a g (α g) := by
      intro m t hm
      rw [map_inv]
      exact (h g).1.1 m t hm
    choose P hP hj using (fun g => (h g).1.2)
    exact ⟨hT,P,hP,hj⟩
  · rintro ⟨hT,P,hP,hj⟩
    have hh (g : Γ) : Transforms w Δ p (a g) (α g) := by
      refine ⟨?_,P g,hP g,hj g⟩
      intro m t hm
      have ht := hT g m t hm
      rw [map_inv] at ht
      exact ht
    intro g
    exact ⟨hh g, by rw [← map_inv, ← map_inv]; exact hh _⟩

theorem assembled [IsAlgClosed k] (a : Γ →* LAut r) (ha : Finite ↥a.range)
    (hspan : ∀ x : Xr r, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (htor : ∀ t : Fin r → kˣ, ∃ x ∈ G, x.val = tor w t)
    (hΔ : ∀ g, ∀ x ∈ Δ, a g x ∈ Δ)
    (hpin : ∀ x ∈ Δ, pinning G w x (p x))
    (huniq : ∀ g, ∃! e : MulAut G, Lift w Δ p (a g) e) :
    ∃ α : Γ →* MulAut G, PinnedDescent.liftPin G w Δ a p α ∧
      (∀ β, PinnedDescent.liftPin G w Δ a p β → β = α) ∧
      Finite ↥(α.range) ∧ (∀ g : Γ, α g = 1 ↔ a g = 1) := by
  have hcomp (g h : Γ) (e s : MulAut G) (h1 : Lift w Δ p (a g) e)
      (h2 : Lift w Δ p (a h) s) : Lift w Δ p (a (g*h)) (e*s) := by
    rw [map_mul]
    apply lift_mul hpin _ (hΔ h) h1 h2
    rw [← map_inv]
    exact hΔ _
  obtain ⟨α,hα,hu,hf,hk⟩ := PinnedAssembly.matrix_assemble G w a ha hspan htor
    (Lift w Δ p) huniq hcomp
    (fun g e h m t hm => by rw [map_inv]; exact h.1.1 m t hm)
  exact ⟨α, (lift_action_iff a α).mp hα, fun β hb =>
    hu β ((lift_action_iff a β).mpr hb),hf,hk⟩

/-- Literal target conclusion for a single side, using the task's local definitions. -/
def Side (R : Finset (Xr r × Xr r)) (Δ : Finset (Xr r)) (a : Γ →* LAut r) : Prop := by
  classical
  let J := Fin r
  let X := J → ℤ
  let pair := fun b d : X => ∑ i, b i * d i
  exact
      ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ),
      let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
      let Z := fun m : ℕ => Bool × Fin m × Fin m
      let ev := fun (t : J → kˣ) (x : X) => ∏ i, t i ^ x i
      let T := fun {m : ℕ} (w : Fin m → X) (t : J → kˣ) =>
        Matrix.diagonal fun i => (ev t (w i)).val
      let coord := fun {m : ℕ} (a b : M m) (i : Z m) =>
        if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
      let pt := fun {m : ℕ} (x : (M m)ˣ) => coord x.val x.inv
      let diff := fun {m : ℕ} (f : MvPolynomial (Z m) k) (t : M m) =>
        (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
          (fun i => Polynomial.C (coord (1 : M m) 1 i) +
            (Polynomial.X : Polynomial k) * Polynomial.C (coord t (-t) i)) f).coeff 1
      let pin := fun {m : ℕ} (H : Subgroup (M m)ˣ) (w : Fin m → X) a (t : M m) =>
        t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
        ∀ f, (∀ x ∈ H, MvPolynomial.eval (pt x) f = 0) → diff f t = 0
      let integral := fun {m : ℕ} (H : Subgroup (M m)ˣ) =>
        ∃ S : Set (MvPolynomial (Z m) ℤ), ∀ x : (M m)ˣ, (x ∈ H ↔
          ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom k) (pt x) f = 0)
      let model := fun {m : ℕ} (G : Subgroup (M m)ˣ) (w : Fin m → X) (D : Finset (X × X)) =>
        let van := fun f : MvPolynomial (Z m) k => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
        let root := fun a : X => a ≠ 0 ∧ ∃ A, pin G w a A
        (∀ f h, van (f*h) → van f ∨ van h) ∧
        (∀ g : (M m)ˣ, (∀ f, van f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
        (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^m = 0) → N = ⊥) ∧
        (∀ a : X, ∃ e : Fin m → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
        (∀ t, ∃ g ∈ G, g.val = T w t) ∧
        (∀ g ∈ G, (∀ t, Commute g.val (T w t)) → ∃ t, g.val = T w t) ∧
        (∀ a b : X, (a,b) ∈ D ↔ root a ∧ pair a b = 2 ∧
          ∃ g ∈ G, ∀ t, g.val * T w t * g.inv =
            T w (fun i => t i / ev t a ^ b i))
      ∀ (G : Subgroup (M n)ˣ) (w : Fin n → X),
      let frame := fun p : X → M n => ∀ x ∈ Δ, pin G w x (p x)
      let overPrime := fun p : X → M n =>
        ∀ x ∈ Δ, ∀ i j, ∃ b : ℤ, (b : k) = p x i j
      let poly := fun (α : Γ →* MulAut G) (F : Γ → Z n → MvPolynomial (Z n) k) =>
        ∀ g (x : G) j, MvPolynomial.eval (pt x.val) (F g j) = pt (α g x).val j
      let liftPin := fun (p : X → M n) (α : Γ →* MulAut G) =>
        (∀ g (x : G) t, x.val.val = T w t →
          (α g x).val.val = T (fun i => a g⁻¹ (w i)) t) ∧
        ∃ F, poly α F ∧ ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j
      0 < n → model G w R →
      (∃ p, frame p ∧ (ringChar k ≠ 0 → integral G → overPrime p)) ∧
      ∀ p, frame p → ∃ α : Γ →* MulAut G,
        liftPin p α ∧ (∀ β, liftPin p β → β = α) ∧
        Finite ↥(α.range) ∧ (∀ g, α g = 1 ↔ a g = 1) ∧
        (∀ F, poly α F → ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j ∧
          ∀ t, pin G w x t → a g x = x → diff (F g (true,i,j)) t = t i j) ∧
        (ringChar k ≠ 0 → integral G → overPrime p →
          ∃ Q : Γ → Z n → MvPolynomial (Z n) ℤ, ∀ g (x : G) j,
            MvPolynomial.eval₂ (Int.castRingHom k) (pt x.val) (Q g j) = pt (α g x).val j)

def Model (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) (R : Finset (Xr r × Xr r)) : Prop :=
    let van := fun f : MP k n => ∀ g ∈ G, eval (point g) f = 0
    let root := fun x => x ≠ 0 ∧ ∃ u, pinning G w x u
    (∀ f h, van (f*h) → van f ∨ van h) ∧
    (∀ g : (Sq k n)ˣ, (∀ f, van f → eval (point g) f = 0) → g ∈ G) ∧
    (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^n = 0) → N = ⊥) ∧
    (∀ y : Xr r, ∃ e : Fin n → ℤ, ∀ j, y j = ∑ i, e i * w i j) ∧
    (∀ t : Fin r → kˣ, ∃ g ∈ G, g.val = tor w t) ∧
    (∀ g ∈ G, (∀ t : Fin r → kˣ, Commute g.val (tor w t)) → ∃ t, g.val = tor w t) ∧
    (∀ b d : Xr r, (b,d) ∈ R ↔ root b ∧ PinCheck.dot b d = 2 ∧
      ∃ g ∈ G, ∀ t : Fin r → kˣ, g.val * tor w t * g.inv =
        tor w (fun i => t i / (∏ j, t j ^ b j) ^ d i))

/-- Two remaining local properties. Neither one asserts an action of Γ. -/
def Lines (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) (Δ : Finset (Xr r)) :=
  ∀ x ∈ Δ, ∀ s t, pinning G w x s → pinning G w x t → ∃ c : k, t = c • s

def LocalStep (R : Finset (Xr r × Xr r)) (Δ : Finset (Xr r)) (B : LAut r) :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (H : Subgroup (Sq K m)ˣ)
    (v : Fin m → Xr r), 0 < m → Model H v R →
    Lines H v Δ ∧ ∀ q : Xr r → Sq K m, (∀ x ∈ Δ, pinning H v x (q x)) →
        ∃! e : MulAut H, Lift v Δ q B e

theorem side_of_local (R : Finset (Xr r × Xr r)) (Δ : Finset (Xr r)) (a : Γ →* LAut r)
    (ha : Finite ↥a.range) (hR : ∀ x ∈ Δ, ∃ y, (x,y) ∈ R)
    (hΔ : ∀ g, ∀ x ∈ Δ, a g x ∈ Δ)
    (localstep : ∀ g : Γ, LocalStep R Δ (a g)) :
    Side R Δ a := by
  classical
  unfold Side
  intro J X pair K fld alg m M Z ev T coord pt diff pin integral model H v frame overPrime poly liftPin hm hH
  have hmod : Model H v R := hH
  obtain ⟨_,_,_,hspan,htor,_,hroot⟩ := hmod
  have hframe : ∀ x ∈ Δ, ∃ t, pinning H v x t := by
    intro x hx
    obtain ⟨y,hy⟩ := hR x hx
    exact ((hroot x y).mp hy).1.2
  refine ⟨PinnedJet.frame Δ hframe, ?_⟩
  intro q hq
  have Hloc := fun g => localstep g K m H v hm hH
  have hpin : ∀ x ∈ Δ, pinning H v x (q x) := hq
  obtain ⟨α,hl,hu,hf,hk⟩ := assembled a ha hspan htor hΔ hpin (fun g => (Hloc g).2 q hpin)
  refine ⟨α,hl,hu,hf,hk,?_,?_⟩
  · intro F hF g x hx i j
    obtain ⟨P,hP,hj⟩ := hl.2
    have hJ : jet (base K m) (dir (q x)) (F g (true,i,j)) = q (a g x) i j := by
      refine (reps (hpin x hx) (Q := P g (true,i,j)) ?_).trans (hj g x hx i j)
      intro y
      exact (hF g y _).trans (hP g y (true,i,j)).symm
    refine ⟨hJ,?_⟩
    intro t ht hfix
    obtain ⟨b,rfl⟩ := (Hloc g).1 x hx _ _ (hpin x hx) ht
    rw [hfix] at hJ
    let l := (jetL (base K m) (F g (true,i,j))).comp (dirL K m)
    have h0 : l (q x) = q x i j := hJ
    change l (b • q x) = (b • q x) i j
    rw [map_smul, h0]
    rfl
  · exact PinnedDescent.matrix_descent H v Δ a q α hΔ hl hu

/-- A pointwise, two-sided criterion. The variables B,C are individual equivalences. -/
def SingleLiftCriterion : Prop := by
  classical
  exact ∀ (r : ℕ) (D : Finset (Xr r × Xr r)) (h : Xr r) (B C : LAut r),
    let pos := D.filter fun u => 0 < PinCheck.dot u.1 h
    let simples := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    (∀ x ∈ D, PinCheck.dot x.1 h ≠ 0) →
    (∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y) →
    (∀ x y, ((B x,C y) ∈ D ↔ (x,y) ∈ D) ∧
      ((B x,C y) ∈ pos ↔ (x,y) ∈ pos)) →
    LocalStep D (simples.image Prod.fst) B ∧
    LocalStep (D.image Prod.swap) (simples.image Prod.snd) C

/-- Conditional reduction only. The consequent is the verbatim frozen statement. -/
theorem from_single (supply : SingleLiftCriterion) :
    (by
  classical
  exact
    ∀ (Γ : Type) [Group Γ] (r : ℕ),
    let J := Fin r
    let X := J → ℤ
    let pair := fun a b : X => ∑ i, a i * b i
    ∀ (D : Finset (X × X)) (h : X) (d c : Γ →* (X ≃ₗ[ℤ] X)),
    let pos := D.filter fun u => 0 < pair u.1 h
    let base := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    let realize := fun (R : Finset (X × X)) (Δ : Finset X) (a : Γ →* (X ≃ₗ[ℤ] X)) =>
      ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ),
      let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
      let Z := fun m : ℕ => Bool × Fin m × Fin m
      let ev := fun (t : J → kˣ) (x : X) => ∏ i, t i ^ x i
      let T := fun {m : ℕ} (w : Fin m → X) (t : J → kˣ) =>
        Matrix.diagonal fun i => (ev t (w i)).val
      let coord := fun {m : ℕ} (a b : M m) (i : Z m) =>
        if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
      let pt := fun {m : ℕ} (x : (M m)ˣ) => coord x.val x.inv
      let diff := fun {m : ℕ} (f : MvPolynomial (Z m) k) (t : M m) =>
        (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
          (fun i => Polynomial.C (coord (1 : M m) 1 i) +
            (Polynomial.X : Polynomial k) * Polynomial.C (coord t (-t) i)) f).coeff 1
      let pin := fun {m : ℕ} (H : Subgroup (M m)ˣ) (w : Fin m → X) a (t : M m) =>
        t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
        ∀ f, (∀ x ∈ H, MvPolynomial.eval (pt x) f = 0) → diff f t = 0
      let integral := fun {m : ℕ} (H : Subgroup (M m)ˣ) =>
        ∃ S : Set (MvPolynomial (Z m) ℤ), ∀ x : (M m)ˣ, (x ∈ H ↔
          ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom k) (pt x) f = 0)
      let model := fun {m : ℕ} (G : Subgroup (M m)ˣ) (w : Fin m → X) (D : Finset (X × X)) =>
        let van := fun f : MvPolynomial (Z m) k => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
        let root := fun a : X => a ≠ 0 ∧ ∃ A, pin G w a A
        (∀ f h, van (f*h) → van f ∨ van h) ∧
        (∀ g : (M m)ˣ, (∀ f, van f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
        (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^m = 0) → N = ⊥) ∧
        (∀ a : X, ∃ e : Fin m → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
        (∀ t, ∃ g ∈ G, g.val = T w t) ∧
        (∀ g ∈ G, (∀ t, Commute g.val (T w t)) → ∃ t, g.val = T w t) ∧
        (∀ a b : X, (a,b) ∈ D ↔ root a ∧ pair a b = 2 ∧
          ∃ g ∈ G, ∀ t, g.val * T w t * g.inv =
            T w (fun i => t i / ev t a ^ b i))
      ∀ (G : Subgroup (M n)ˣ) (w : Fin n → X),
      let frame := fun p : X → M n => ∀ x ∈ Δ, pin G w x (p x)
      let overPrime := fun p : X → M n =>
        ∀ x ∈ Δ, ∀ i j, ∃ b : ℤ, (b : k) = p x i j
      let poly := fun (α : Γ →* MulAut G) (F : Γ → Z n → MvPolynomial (Z n) k) =>
        ∀ g (x : G) j, MvPolynomial.eval (pt x.val) (F g j) = pt (α g x).val j
      let liftPin := fun (p : X → M n) (α : Γ →* MulAut G) =>
        (∀ g (x : G) t, x.val.val = T w t →
          (α g x).val.val = T (fun i => a g⁻¹ (w i)) t) ∧
        ∃ F, poly α F ∧ ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j
      0 < n → model G w R →
      (∃ p, frame p ∧ (ringChar k ≠ 0 → integral G → overPrime p)) ∧
      ∀ p, frame p → ∃ α : Γ →* MulAut G,
        liftPin p α ∧ (∀ β, liftPin p β → β = α) ∧
        Finite ↥(α.range) ∧ (∀ g, α g = 1 ↔ a g = 1) ∧
        (∀ F, poly α F → ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j ∧
          ∀ t, pin G w x t → a g x = x → diff (F g (true,i,j)) t = t i j) ∧
        (ringChar k ≠ 0 → integral G → overPrime p →
          ∃ Q : Γ → Z n → MvPolynomial (Z n) ℤ, ∀ g (x : G) j,
            MvPolynomial.eval₂ (Int.castRingHom k) (pt x.val) (Q g j) = pt (α g x).val j)
    Finite ↥(d.range) →
    (∀ x ∈ D, pair x.1 h ≠ 0) →
    (∀ g x y, pair (d g x) (c g y) = pair x y) →
    (∀ g x y, ((d g x,c g y) ∈ D ↔ (x,y) ∈ D) ∧
      ((d g x,c g y) ∈ pos ↔ (x,y) ∈ pos)) →
    Finite ↥(c.range) ∧ (∀ g, d g = 1 ↔ c g = 1) ∧
    (∀ g x y, (d g x,c g y) ∈ base ↔ (x,y) ∈ base) ∧
    (∃ h₀ : X, (∀ g, c g h₀ = h₀) ∧
      (∀ u ∈ D, pair u.1 h₀ ≠ 0 ∧ (0 < pair u.1 h₀ ↔ u ∈ pos)) ∧
      ∀ (m : ℕ) (w v : Fin m → X) (σ τ : Γ →* Equiv.Perm (Fin m)),
        (∀ g i, w (σ g i) = d g (w i)) → (∀ g i, v (τ g i) = c g (v i)) →
        (∀ g i, pair (w (σ g i)) h₀ = pair (w i) h₀) ∧
        (∀ g i j, pair (w (σ g i)) (v (τ g j)) = pair (w i) (v j))) ∧
    realize D (base.image Prod.fst) d ∧
    realize (D.image Prod.swap) (base.image Prod.snd) c) := by
  classical
  intro Γ inst r J X pair D h d c pos b realize hd hreg hp hs
  obtain ⟨hc,hker,hb,hv⟩ := PinCheck.lattice Γ r D h d c hd hreg hp hs
  have localpair (g : Γ) : LocalStep D (b.image Prod.fst) (d g) ∧
      LocalStep (D.image Prod.swap) (b.image Prod.snd) (c g) := by
    have hh := supply r D h (d g) (c g) hreg (hp g) (hs g)
    have heq : b = (D.filter fun u => 0 < PinCheck.dot u.1 h).filter
        (fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1) := by
      ext u
      simp only [b, pos, Finset.mem_filter]
      rfl
    rw [heq]
    exact hh
  have occur (u) (h0 : u ∈ b) : u ∈ D := by
    simp only [b, pos, Finset.mem_filter] at h0
    exact h0.1.1
  refine ⟨hc,hker,hb,hv,?_,?_⟩
  · apply side_of_local D (b.image Prod.fst) d hd _ _ (fun g => (localpair g).1)
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j,occur _ hu⟩
    · intro g x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(d g i, c g j), (hb g i j).mpr hu,rfl⟩
  · apply side_of_local (D.image Prod.swap) (b.image Prod.snd) c hc _ _
      (fun g => (localpair g).2)
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, Finset.mem_image.mpr ⟨(i,j),occur _ hu,rfl⟩⟩
    · intro g x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(d g i, c g j), (hb g i j).mpr hu,rfl⟩


end
end PinBundle



/- A polynomial patching argument for a pointwise endomorphism of a closed
   matrix group. The local formula is required only at the points of one
   nonempty principal open. No smoothness or field-characteristic restriction. -/
namespace PinnedPatch
noncomputable section
open MvPolynomial Orbit4
variable {n : ℕ} {k : Type} [Field k]
abbrev Poly (k : Type) [Field k] (n : ℕ) := MvPolynomial (Idx n) k

variable {G : Subgroup (Sq k n)ˣ}

def denominators (f : G → k) : Ideal (Poly k n) := by
  refine { carrier := {d | ∃ p : Poly k n, ∀ x : G, eval (point x.val) d * f x = eval (point x.val) p}, add_mem' := ?_,
           zero_mem' := ⟨0, fun x => by rw [map_zero,zero_mul]⟩, smul_mem' := ?_ }
  · rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x => by rw [map_add,add_mul,hp,hq,map_add]⟩
  · rintro a b ⟨p,hp⟩
    refine ⟨a*p,fun x => ?_⟩
    rw [smul_eq_mul,map_mul,mul_assoc,hp,map_mul]

theorem patch [IsAlgClosed k] (hclosed : closedG G (RingHom.id k)) (f : G → k)
    (hl : ∀ x : G, ∃ d ∈ denominators f, eval (point x.val) d ≠ 0) :
    ∃ p : Poly k n, ∀ x : G, eval (point x.val) p = f x := by
  classical
  have top : denominators f = ⊤ := by
    by_contra h
    obtain ⟨M,hmax,hM⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨y,rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
    have zero (d : Poly k n) (hd : d ∈ denominators f) : eval y d = 0 := by
      have e := (mem_vanishingIdeal_singleton_iff y d).mp (hM hd)
      simpa only [aeval_eq_eval] using e
    obtain ⟨x,hx⟩ := read_units G (RingHom.id k) hclosed y (by
      intro d hd
      change eval y d = 0
      apply zero
      refine ⟨0, fun z => ?_⟩
      have he : eval (point z.val) d = 0 := hd z.val z.property
      rw [he,zero_mul,map_zero])
    obtain ⟨d,hd,hn⟩ := hl x
    exact hn (hx.symm ▸ zero d hd)
  have h : (1 : Poly k n) ∈ denominators f := top.symm ▸ (show (1 : Poly k n) ∈ (⊤ : Ideal (Poly k n)) from trivial)
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => by simpa using (hp x).symm⟩

def left (x : (Sq k n)ˣ) (a : Idx n) : Poly k n :=
  if a.1 then ∑ l, C (x.val a.2.1 l) * X (true,l,a.2.2)
  else ∑ l, X (false,a.2.1,l) * C (x.inv l a.2.2)

theorem left_eval (x y : (Sq k n)ˣ) (a : Idx n) :
    eval (point y) (left x a) = point (x*y) a := by
  rcases a with ⟨b,i,j⟩
  cases b <;> simp [left,point,Matrix.mul_apply]

theorem shift (x y : (Sq k n)ˣ) (p : Poly k n) :
    eval (point y) (bind₁ (left x) p) = eval (point (x*y)) p := by
  rw [Orbit4.eval_bind]
  simp only [left_eval]

def mix (x : (Sq k n)ˣ) (P : Idx n → Poly k n) (a : Idx n) : Poly k n :=
  if a.1 then ∑ l, C (x.val a.2.1 l) * P (true,l,a.2.2)
  else ∑ l, P (false,a.2.1,l) * C (x.inv l a.2.2)

theorem mix_eval (x y z : (Sq k n)ˣ) (c : k) (P : Idx n → Poly k n)
    (h : ∀ i, eval (point y) (P i) = c * point z i) (a : Idx n) :
    eval (point y) (mix x P a) = c * point (x*z) a := by
  rcases a with ⟨b,i,j⟩
  have hinv : (x*z).inv = z.inv*x.inv := rfl
  cases b <;>
    simp only [mix, Bool.false_eq_true, ite_false, ite_true, map_sum, map_mul, eval_C, h,
      point, Units.val_mul, hinv, Matrix.mul_apply, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

def Chart (e : G →* G) :=
  ∃ (u : G) (d : Poly k n) (P : Idx n → Poly k n),
    eval (point u.val) d ≠ 0 ∧ ∀ y : G, eval (point y.val) d ≠ 0 →
      ∀ i, eval (point y.val) (P i) = eval (point y.val) d * point (e y).val i

theorem global_poly [IsAlgClosed k] (hclosed : closedG G (RingHom.id k))
    (e : G →* G) (hl : Chart e) :
    ∃ F : Idx n → Poly k n, ∀ (x : G) i, eval (point x.val) (F i) = point (e x).val i := by
  classical
  obtain ⟨u,d,P,h0,hp⟩ := hl
  have each (i : Idx n) : ∃ f : Poly k n, ∀ x : G,
      eval (point x.val) f = point (e x).val i := by
    apply patch hclosed (fun x => point (e x).val i)
    intro x
    let b : G := u * x⁻¹
    let d' := bind₁ (left b.val) d
    refine ⟨d'*d',?_,?_⟩
    · refine ⟨d' * bind₁ (left b.val) (mix (e b⁻¹).val P i), ?_⟩
      intro y
      rw [map_mul, map_mul, mul_assoc]
      by_cases hy : eval (point y.val) d' = 0
      · rw [hy,zero_mul,zero_mul]
      apply congrArg (eval (point y.val) d' * ·)
      have he : eval (point y.val) d' = eval (point (b*y).val) d := shift b.val y.val d
      rw [he,shift]
      rw [he] at hy
      have m := mix_eval (e b⁻¹).val (b*y).val (e (b*y)).val _ P (hp (b*y) hy) i
      have hmul : (e b⁻¹).val * (e (b*y)).val = (e y).val := by
        change (e b⁻¹ * e (b*y)).val = _
        rw [← map_mul, inv_mul_cancel_left]
      rw [hmul] at m
      exact m.symm
    · have he : eval (point x.val) d' = eval (point (b*x).val) d := shift b.val x.val d
      have hb : b*x = u := by simp [b]
      rw [map_mul, he, hb]
      exact mul_ne_zero h0 h0
  choose F hF using each
  exact ⟨F,fun x i => hF i x⟩

end
end PinnedPatch

namespace PinLocal
noncomputable section
variable {G H : Type} [Group G] [Group H]

/-- An elementary replacement for birational group-law extension. -/
def Thick (S : Set G) := ∀ x y z : G, ∃ w ∈ S, x*w ∈ S ∧ y*w ∈ S ∧ z*w ∈ S

def LocalMul (S : Set G) (f : G → H) :=
  ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S → f (x*y) = f x * f y

theorem translate_unique {S : Set G} {f : G → H} (hS : Thick S) (hm : LocalMul S f)
    (x y z : G) (hy : y ∈ S) (hxy : x*y ∈ S) (hz : z ∈ S) (hxz : x*z ∈ S) :
    f (x*y) * (f y)⁻¹ = f (x*z) * (f z)⁻¹ := by
  obtain ⟨w,hw,hxw,hyw,hzw⟩ := hS x y⁻¹ z⁻¹
  have aux (a : G) (ha : a ∈ S) (hxa : x*a ∈ S) (haw : a⁻¹*w ∈ S) :
      f (x*w) * (f w)⁻¹ = f (x*a) * (f a)⁻¹ := by
    have h1 := hm a ha _ haw (by simpa)
    have h2 := hm (x*a) hxa _ haw (by simpa only [mul_assoc, mul_inv_cancel_left])
    rw [mul_inv_cancel_left] at h1
    rw [mul_assoc, mul_inv_cancel_left] at h2
    rw [h1,h2,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  exact (aux y hy hxy hyw).symm.trans (aux z hz hxz hzw)

theorem extend {S : Set G} {f : G → H} (hS : Thick S) (hm : LocalMul S f) :
    ∃! e : G →* H, ∀ x ∈ S, e x = f x := by
  classical
  have some (x : G) : ∃ y ∈ S, x*y ∈ S := by
    obtain ⟨y,hy,hxy,_⟩ := hS x 1 1
    exact ⟨y,hy,hxy⟩
  choose w hw hx using some
  let e : G → H := fun x => f (x*w x) * (f (w x))⁻¹
  have formula (x y : G) (h : y ∈ S) (h' : x*y ∈ S) :
      e x = f (x*y) * (f y)⁻¹ :=
    translate_unique hS hm x _ _ (hw x) (hx x) h h'
  have he (x : G) (h : x ∈ S) : e x = f x := by
    unfold e
    rw [hm x h _ (hw x) (hx x),mul_inv_cancel_right]
  have he1 : e 1 = 1 := by simp [e]
  have he2 (x y : G) : e (x*y) = e x * e y := by
    obtain ⟨u,hu,hy,hxy,_⟩ := hS y (x*y) 1
    rw [formula _ _ hu hxy, formula x _ hy (by rwa [← mul_assoc]), formula y _ hu hy]
    simp only [mul_assoc,inv_mul_cancel_left]
  let E : G →* H := ⟨⟨e,he1⟩,he2⟩
  refine ⟨E,he,?_⟩
  intro b hb
  apply MonoidHom.ext
  intro x
  change b x = e x
  rw [formula _ _ (hw x) (hx x), ← hb _ (hx x), ← hb _ (hw x), map_mul, mul_inv_cancel_right]

theorem auto_of_chart {S : Set G} {f : G → G} (hS : Thick S) (hm : LocalMul S f)
    (hi : Set.InjOn f S) (hr : Thick (f '' S)) :
    ∃! e : MulAut G, ∀ x ∈ S, e x = f x := by
  classical
  obtain ⟨e,he,hu⟩ := extend hS hm
  have hinj : Function.Injective e := by
    intro x y h
    obtain ⟨z,_,hx,hy,_⟩ := hS x y 1
    apply mul_right_cancel (b := z)
    apply hi hx hy
    rw [← he _ hx, ← he _ hy, map_mul, map_mul, h]
  have hsurj : Function.Surjective e := by
    intro x
    obtain ⟨y,⟨u,hu',hy⟩,⟨v,hv',hv⟩,_⟩ := hr x 1 1
    refine ⟨v*u⁻¹,?_⟩
    rw [map_mul,map_inv,he _ hu',he _ hv',hy,hv,mul_inv_cancel_right]
  refine ⟨MulEquiv.ofBijective e ⟨hinj,hsurj⟩,he,?_⟩
  intro b hb
  apply MulEquiv.ext
  intro x
  exact DFunLike.congr_fun (hu b.toMonoidHom hb) x
end
end PinLocal


namespace PinnedPatch
noncomputable section
open Orbit4 MvPolynomial PinLocal
variable {n : ℕ} {k : Type} [Field k] {G : Subgroup (Sq k n)ˣ}

def principal (G : Subgroup (Sq k n)ˣ) (d : Poly k n) : Set G :=
  {x | eval (point x.val) d ≠ 0}

def Irred (G : Subgroup (Sq k n)ˣ) :=
  ∀ p q, vset G (RingHom.id k) (p*q) →
    vset G (RingHom.id k) p ∨ vset G (RingHom.id k) q

theorem intersect (hg : Irred G) {p q : Poly k n}
    (hp : (principal G p).Nonempty) (hq : (principal G q).Nonempty) :
    (principal G (p*q)).Nonempty := by
  by_contra hn
  have hv : vset G (RingHom.id k) (p*q) := by
    intro x hx
    by_contra h
    exact hn ⟨⟨x,hx⟩,h⟩
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  rcases hg _ _ hv with h|h
  · exact ha (h a.val a.property)
  · exact hb (h b.val b.property)

theorem thick (hg : Irred G) {p : Poly k n} (hp : (principal G p).Nonempty) :
    Thick (principal G p) := by
  intro x y z
  have ht (b : G) : (principal G (bind₁ (left b.val) p)).Nonempty := by
    obtain ⟨u,hu⟩ := hp
    refine ⟨b⁻¹*u,?_⟩
    change eval (point (b⁻¹*u).val) (bind₁ (left b.val) p) ≠ 0
    rw [shift,show b.val * (b⁻¹*u).val = u.val from congrArg Subtype.val (mul_inv_cancel_left b u)]
    exact hu
  obtain ⟨w,hw⟩ := intersect hg hp (intersect hg (ht x) (intersect hg (ht y) (ht z)))
  simp only [principal,Set.mem_ofPred_eq,map_mul,shift,ne_eq,mul_eq_zero,not_or] at hw
  exact ⟨w,hw⟩

def Rep (e : MulAut G) :=
  ∃ F : Idx n → Poly k n, ∀ (x : G) i, eval (point x.val) (F i) = point (e x).val i

/-- A local rational group law and rational inverse on two principal opens
give a unique global automorphism with polynomial representatives in both directions. -/
theorem from_open [IsAlgClosed k] (hc : closedG G (RingHom.id k))
    (hg : Irred G) (d t : Poly k n) (P Q : Idx n → Poly k n) (f : G → G)
    (hd : (principal G d).Nonempty) (hm : LocalMul (principal G d) f)
    (hi : Set.InjOn f (principal G d)) (hr : f '' principal G d = principal G t)
    (hp : ∀ x ∈ principal G d, ∀ i, eval (point x.val) (P i) =
      eval (point x.val) d * point (f x).val i)
    (hq : ∀ x ∈ principal G d, ∀ i, eval (point (f x).val) (Q i) =
      eval (point (f x).val) t * point x.val i) :
    ∃! e : MulAut G, (∀ x ∈ principal G d, e x = f x) ∧ Rep e ∧ Rep e⁻¹ := by
  have ht : (principal G t).Nonempty := hr ▸ hd.image f
  obtain ⟨e,he,hu⟩ := auto_of_chart (thick hg hd) hm hi (by rw [hr]; exact thick hg ht)
  refine ⟨e,⟨he,?_,?_⟩,fun b hb => hu b hb.1⟩
  · obtain ⟨u,hu'⟩ := hd
    apply global_poly hc e.toMonoidHom
    refine ⟨u,d,P,hu',?_⟩
    intro y hy i
    erw [he y hy]
    exact hp y hy i
  · obtain ⟨v,hv⟩ := ht
    apply global_poly hc (e⁻¹).toMonoidHom
    refine ⟨v,t,Q,hv,?_⟩
    intro y hy i
    have h : y ∈ f '' principal G d := hr.symm ▸ (show y ∈ principal G t from hy)
    obtain ⟨x,hx,rfl⟩ := h
    have eq : e⁻¹ (f x) = x := by rw [← he x hx]; exact e.symm_apply_apply x
    erw [eq]
    exact hq x hx i

end
end PinnedPatch


namespace PinOpen
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle PinnedPatch PinLocal

variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
variable {w : Fin n → Xr r} {Δ : Finset (Xr r)} {p : Xr r → Sq k n} {B C : LAut r}

def Realizes (w : Fin n → Xr r) (Δ : Finset (Xr r)) (p : Xr r → Sq k n)
    (B : LAut r) (e : G →* G) :=
  (∀ (m : G) (t : Fin r → kˣ), m.val.val = tor w t →
      (e m).val.val = tor (fun i => B⁻¹ (w i)) t) ∧
  ∃ P : Idx n → MP k n,
    (∀ (m : G) j, eval (point m.val) (P j) = point (e m).val j) ∧
    ∀ x ∈ Δ, ∀ i, jet (base k n) (dir (p x)) (P i) = dir (p (B x)) i

/-- A forward chart only. Values of f off the principal open are irrelevant. -/
def ChartFor (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) (Δ : Finset (Xr r))
    (p : Xr r → Sq k n) (B : LAut r) :=
  ∃ (d : MP k n) (P : Idx n → MP k n) (f : G → G),
    eval (base k n) d ≠ 0 ∧ LocalMul (principal G d) f ∧
    (∀ (m : G) (t : Fin r → kˣ), m.val.val = tor w t →
      m ∈ principal G d ∧ (f m).val.val = tor (fun i => B⁻¹ (w i)) t) ∧
    (∀ m ∈ principal G d, ∀ i, eval (point m.val) (P i) =
      eval (point m.val) d * point (f m).val i) ∧
    ∀ x ∈ Δ, ∀ i, jet (base k n) (dir (p x)) (P i) =
      eval (base k n) d * dir (p (B x)) i + jet (base k n) (dir (p x)) d * base k n i

theorem chart_end [IsAlgClosed k] (hc : closedG G (RingHom.id k)) (hg : Irred G)
    (hpin : ∀ x ∈ Δ, pinning G w x (p x)) (hu : ChartFor G w Δ p B) :
    ∃ e : G →* G, Realizes w Δ p B e := by
  obtain ⟨d,P,f,hd,hm,ht,hp,hj⟩ := hu
  obtain ⟨e,he,_⟩ := PinLocal.extend (thick hg (show (principal G d).Nonempty from ⟨1,hd⟩)) hm
  have chart : PinnedPatch.Chart e := by
    refine ⟨1,d,P,hd,?_⟩
    intro x hx i
    rw [he x hx]
    exact hp x hx i
  obtain ⟨F,hF⟩ := global_poly hc e chart
  refine ⟨e,?_,F,hF,?_⟩
  · intro m t h
    rw [he _ (ht m t h).1]
    exact (ht m t h).2
  intro x hx i
  have eq : ∀ y : G, eval (point y.val) (P i) = eval (point y.val) (d*F i) := by
    have hv : vset G (RingHom.id k) (d*(P i - d*F i)) := by
      intro m hm'
      let u : G := ⟨m,hm'⟩
      change eval (point u.val) (d*(P i - d*F i)) = 0
      rw [map_mul,map_sub,map_mul]
      by_cases h : eval (point u.val) d = 0
      · rw [h,zero_mul]
      rw [hp u h i,hF,he _ h,sub_self,mul_zero]
    have h0 : ¬ vset G (RingHom.id k) d := fun h => hd (h 1 G.one_mem)
    intro y
    have hh : eval (point y.val) (P i - d*F i) = 0 := (hg _ _ hv).resolve_left h0 _ y.property
    rwa [map_sub,sub_eq_zero] at hh
  have htang := PinnedJet.reps (hpin x hx) eq
  have hbase : eval (base k n) (F i) = base k n i := by
    have h := hF 1 i
    rw [map_one] at h
    exact h
  rw [hj x hx i,jet_mul,hbase] at htang
  exact (mul_left_cancel₀ hd (add_right_cancel htang)).symm

theorem comp {e f : G →* G} (hC : ∀ x ∈ Δ, C x ∈ Δ)
    (he : Realizes w Δ p B e) (hf : Realizes w Δ p C f) :
    Realizes w Δ p (B*C) (e.comp f) := by
  obtain ⟨heT,P,hP,hp⟩ := he
  obtain ⟨hfT,Q,hQ,hq⟩ := hf
  constructor
  · intro m t hm
    have H := heT (f m) (pushT C⁻¹ t) (by rw [push_tor]; exact hfT m t hm)
    rw [push_tor] at H
    rw [mul_inv_rev]
    exact H
  refine ⟨fun j => bind₁ Q (P j), ?_, ?_⟩
  · intro m j
    rw [eval_bind]
    simp only [hQ]
    exact hP _ _
  intro x hx i
  have hQD : (fun u => jet (base k n) (dir (p x)) (Q u)) = dir (p (C x)) :=
    funext (hq x hx)
  have hQB : (fun u => eval (base k n) (Q u)) = base k n := by
    funext u
    have hh := hQ 1 u
    rw [map_one] at hh
    exact hh
  rw [jet_bind,hQD,hQB]
  exact hp _ (hC x hx) i


theorem toEnd {a : MulAut G} (hpin : ∀ x ∈ Δ, pinning G w x (p x))
    (ha : Transforms w Δ p B a) : Realizes w Δ p B a.toMonoidHom := by
  obtain ⟨ht,P,hP,hj⟩ := ha
  refine ⟨ht,P,hP,?_⟩
  intro x hx i
  have hT := tangent_map a P (fun j m => hP m j) (ptan (hpin x hx))
  have hs : mat (jet (base k n) (dir (p x)) ∘ P) true = p (B x) := by
    ext u v
    exact hj x hx u v
  exact congrFun ((vector_dir hT).trans (congrArg dir hs)) i

def Rigid (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) (Δ : Finset (Xr r))
    (p : Xr r → Sq k n) :=
  ∀ e : G →* G, Realizes w Δ p 1 e → ∀ x : G, e x = x

theorem unique_lift [IsAlgClosed k] (hc : closedG G (RingHom.id k)) (hg : Irred G)
    (hpin : ∀ x ∈ Δ, pinning G w x (p x))
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (ht : ∀ x ∈ Δ, B⁻¹ x ∈ Δ)
    (hu : ChartFor G w Δ p B) (hv : ChartFor G w Δ p B⁻¹)
    (hr : Rigid G w Δ p) : ∃! e : MulAut G, Lift w Δ p B e := by
  obtain ⟨e,he⟩ := chart_end hc hg hpin hu
  obtain ⟨f,hf⟩ := chart_end hc hg hpin hv
  have leftI : ∀ x, f (e x) = x := by
    apply hr (f.comp e)
    simpa only [inv_mul_cancel] using comp hs hf he
  have rightI (u : G →* G) (h : Realizes w Δ p B u) : ∀ x, u (f x) = x := by
    apply hr (u.comp f)
    simpa only [mul_inv_cancel] using comp ht h hf
  let a : MulAut G := {
    toFun := e
    invFun := f
    left_inv := leftI
    right_inv := rightI e he
    map_mul' := map_mul e }
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · obtain ⟨h,P,hP,hj⟩ := he
    exact ⟨h,P,hP,fun x hx i j => hj x hx (true,i,j)⟩
  · obtain ⟨h,P,hP,hj⟩ := hf
    exact ⟨h,P,hP,fun x hx i j => hj x hx (true,i,j)⟩
  intro b hb
  apply MulEquiv.ext
  intro x
  have h : b (f (e x)) = e x := rightI b.toMonoidHom (toEnd hpin hb.1) (e x)
  rw [leftI] at h
  exact h


def OpenStep (R : Finset (Xr r × Xr r)) (Δ : Finset (Xr r)) (B : LAut r) :=
  (∀ x ∈ Δ, B x ∈ Δ) ∧ (∀ x ∈ Δ, B⁻¹ x ∈ Δ) ∧
  ∀ (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (H : Subgroup (Sq K m)ˣ)
    (v : Fin m → Xr r), 0 < m → Model H v R →
    Lines H v Δ ∧ ∀ q : Xr r → Sq K m, (∀ x ∈ Δ, pinning H v x (q x)) →
      ChartFor H v Δ q B ∧ ChartFor H v Δ q B⁻¹ ∧ Rigid H v Δ q

theorem to_local {R : Finset (Xr r × Xr r)} (step : OpenStep R Δ B) : LocalStep R Δ B := by
  intro K fld alg m H v hm hH
  obtain ⟨hl,hw⟩ := step.2.2 K m H v hm hH
  refine ⟨hl,?_⟩
  intro q hq
  obtain ⟨hf,hi,hr⟩ := hw q hq
  exact unique_lift hH.2.1 hH.1 hq step.1 step.2.1 hf hi hr

def OpenCriterion : Prop := by
  classical
  exact ∀ (r : ℕ) (D : Finset (Xr r × Xr r)) (h : Xr r) (B C : LAut r),
    let pos := D.filter fun u => 0 < PinCheck.dot u.1 h
    let simples := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    (∀ x ∈ D, PinCheck.dot x.1 h ≠ 0) →
    (∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y) →
    (∀ x y, ((B x,C y) ∈ D ↔ (x,y) ∈ D) ∧
      ((B x,C y) ∈ pos ↔ (x,y) ∈ pos)) →
    OpenStep D (simples.image Prod.fst) B ∧
    OpenStep (D.image Prod.swap) (simples.image Prod.snd) C

theorem to_single (h : OpenCriterion) : SingleLiftCriterion := by
  intro r D v B C pos simples hreg hp hs
  obtain ⟨hd,hc⟩ := h r D v B C hreg hp hs
  exact ⟨to_local hd,to_local hc⟩

/-- A conditional theorem. No existence of a chart or rigidity theorem is postulated globally. -/
def Target : Prop := (by
  classical
  exact
    ∀ (Γ : Type) [Group Γ] (r : ℕ),
    let J := Fin r
    let X := J → ℤ
    let pair := fun a b : X => ∑ i, a i * b i
    ∀ (D : Finset (X × X)) (h : X) (d c : Γ →* (X ≃ₗ[ℤ] X)),
    let pos := D.filter fun u => 0 < pair u.1 h
    let base := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    let realize := fun (R : Finset (X × X)) (Δ : Finset X) (a : Γ →* (X ≃ₗ[ℤ] X)) =>
      ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ),
      let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
      let Z := fun m : ℕ => Bool × Fin m × Fin m
      let ev := fun (t : J → kˣ) (x : X) => ∏ i, t i ^ x i
      let T := fun {m : ℕ} (w : Fin m → X) (t : J → kˣ) =>
        Matrix.diagonal fun i => (ev t (w i)).val
      let coord := fun {m : ℕ} (a b : M m) (i : Z m) =>
        if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
      let pt := fun {m : ℕ} (x : (M m)ˣ) => coord x.val x.inv
      let diff := fun {m : ℕ} (f : MvPolynomial (Z m) k) (t : M m) =>
        (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
          (fun i => Polynomial.C (coord (1 : M m) 1 i) +
            (Polynomial.X : Polynomial k) * Polynomial.C (coord t (-t) i)) f).coeff 1
      let pin := fun {m : ℕ} (H : Subgroup (M m)ˣ) (w : Fin m → X) a (t : M m) =>
        t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
        ∀ f, (∀ x ∈ H, MvPolynomial.eval (pt x) f = 0) → diff f t = 0
      let integral := fun {m : ℕ} (H : Subgroup (M m)ˣ) =>
        ∃ S : Set (MvPolynomial (Z m) ℤ), ∀ x : (M m)ˣ, (x ∈ H ↔
          ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom k) (pt x) f = 0)
      let model := fun {m : ℕ} (G : Subgroup (M m)ˣ) (w : Fin m → X) (D : Finset (X × X)) =>
        let van := fun f : MvPolynomial (Z m) k => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
        let root := fun a : X => a ≠ 0 ∧ ∃ A, pin G w a A
        (∀ f h, van (f*h) → van f ∨ van h) ∧
        (∀ g : (M m)ˣ, (∀ f, van f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
        (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^m = 0) → N = ⊥) ∧
        (∀ a : X, ∃ e : Fin m → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
        (∀ t, ∃ g ∈ G, g.val = T w t) ∧
        (∀ g ∈ G, (∀ t, Commute g.val (T w t)) → ∃ t, g.val = T w t) ∧
        (∀ a b : X, (a,b) ∈ D ↔ root a ∧ pair a b = 2 ∧
          ∃ g ∈ G, ∀ t, g.val * T w t * g.inv =
            T w (fun i => t i / ev t a ^ b i))
      ∀ (G : Subgroup (M n)ˣ) (w : Fin n → X),
      let frame := fun p : X → M n => ∀ x ∈ Δ, pin G w x (p x)
      let overPrime := fun p : X → M n =>
        ∀ x ∈ Δ, ∀ i j, ∃ b : ℤ, (b : k) = p x i j
      let poly := fun (α : Γ →* MulAut G) (F : Γ → Z n → MvPolynomial (Z n) k) =>
        ∀ g (x : G) j, MvPolynomial.eval (pt x.val) (F g j) = pt (α g x).val j
      let liftPin := fun (p : X → M n) (α : Γ →* MulAut G) =>
        (∀ g (x : G) t, x.val.val = T w t →
          (α g x).val.val = T (fun i => a g⁻¹ (w i)) t) ∧
        ∃ F, poly α F ∧ ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j
      0 < n → model G w R →
      (∃ p, frame p ∧ (ringChar k ≠ 0 → integral G → overPrime p)) ∧
      ∀ p, frame p → ∃ α : Γ →* MulAut G,
        liftPin p α ∧ (∀ β, liftPin p β → β = α) ∧
        Finite ↥(α.range) ∧ (∀ g, α g = 1 ↔ a g = 1) ∧
        (∀ F, poly α F → ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j ∧
          ∀ t, pin G w x t → a g x = x → diff (F g (true,i,j)) t = t i j) ∧
        (ringChar k ≠ 0 → integral G → overPrime p →
          ∃ Q : Γ → Z n → MvPolynomial (Z n) ℤ, ∀ g (x : G) j,
            MvPolynomial.eval₂ (Int.castRingHom k) (pt x.val) (Q g j) = pt (α g x).val j)
    Finite ↥(d.range) →
    (∀ x ∈ D, pair x.1 h ≠ 0) →
    (∀ g x y, pair (d g x) (c g y) = pair x y) →
    (∀ g x y, ((d g x,c g y) ∈ D ↔ (x,y) ∈ D) ∧
      ((d g x,c g y) ∈ pos ↔ (x,y) ∈ pos)) →
    Finite ↥(c.range) ∧ (∀ g, d g = 1 ↔ c g = 1) ∧
    (∀ g x y, (d g x,c g y) ∈ base ↔ (x,y) ∈ base) ∧
    (∃ h₀ : X, (∀ g, c g h₀ = h₀) ∧
      (∀ u ∈ D, pair u.1 h₀ ≠ 0 ∧ (0 < pair u.1 h₀ ↔ u ∈ pos)) ∧
      ∀ (m : ℕ) (w v : Fin m → X) (σ τ : Γ →* Equiv.Perm (Fin m)),
        (∀ g i, w (σ g i) = d g (w i)) → (∀ g i, v (τ g i) = c g (v i)) →
        (∀ g i, pair (w (σ g i)) h₀ = pair (w i) h₀) ∧
        (∀ g i j, pair (w (σ g i)) (v (τ g j)) = pair (w i) (v j))) ∧
    realize D (base.image Prod.fst) d ∧
    realize (D.image Prod.swap) (base.image Prod.snd) c)

theorem from_charts (h : OpenCriterion) : Target := PinBundle.from_single (to_single h)

end
end PinOpen



namespace PinRigidity
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle PinOpen
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
variable {w : Fin n → Xr r} {Δ : Finset (Xr r)} {p : Xr r → Sq k n}
variable {U V : k → G} {T : Set G} {b : kˣ → G}

abbrev LinePoly (k : Type) [Field k] := MvPolynomial Unit k
def Along (U : k → G) (P : Idx n → LinePoly k) :=
  ∀ (s : Unit → k) i, eval s (P i) = point (U (s ())).val i
def Scales (U : k → G) (t : G) (a : k) :=
  ∀ s : k, t * U s = U (a*s) * t

/-- A statement about points on a single ray, independent of any endomorphism.
The last field asks only about values at 1 of equivariant polynomial curves. -/
structure Ray (T : Set G) (U : k → G) : Prop where
  zero : U 0 = 1
  poly : ∃ P, Along U P
  scales : ∀ a : k, a ≠ 0 → ∃ t ∈ T, Scales U t a
  full : ∀ V : k → G, V 0 = 1 → (∃ P, Along V P) →
    (∀ t ∈ T, ∀ a : k, Scales U t a → Scales V t a) → ∃ c, V 1 = U c

theorem ray_scalar (hu : Ray T U) (e : G →* G) (ht : ∀ t ∈ T, e t = t)
    (F : Idx n → MP k n) (hf : ∀ (m : G) i, eval (point m.val) (F i) = point (e m).val i) :
    ∃ c : k, ∀ s : k, e (U s) = U (c*s) := by
  obtain ⟨P,hP⟩ := hu.poly
  unfold Along at hP
  have eqv (t : G) (ht' : t ∈ T) (a : k) (h : Scales U t a) : Scales (e ∘ U) t a := by
    intro s
    simpa only [Function.comp_apply,map_mul,ht t ht'] using congrArg e (h s)
  have av : Along (e ∘ U) (fun i => bind₁ P (F i)) := by
    intro s i
    rw [eval_bind]
    simp only [hP]
    exact hf _ _
  obtain ⟨c,hc⟩ := hu.full (e ∘ U) (by simp [hu.zero]) ⟨_,av⟩ eqv
  refine ⟨c,?_⟩
  intro s
  by_cases hs : s = 0
  · simp [hs,hu.zero]
  obtain ⟨t,ht',hs'⟩ := hu.scales s hs
  have h := eqv t ht' s hs' 1
  rw [hc,hs' c,mul_one,mul_comm s c] at h
  exact (mul_right_cancel h).symm

def Initial (U : k → G) (A : Sq k n) :=
  ∃ P, Along U P ∧ ∀ i, jet (0 : Unit → k) 1 (P i) = dir A i

theorem scalar_one [Infinite k] {A : Sq k n} (ha : A ≠ 0) (h0 : U 0 = 1)
    (hu : Initial U A) (e : G →* G)
    (F : Idx n → MP k n) (hf : ∀ (m : G) i, eval (point m.val) (F i) = point (e m).val i)
    (hj : ∀ i, jet (base k n) (dir A) (F i) = dir A i)
    (c : k) (hc : ∀ s, e (U s) = U (c*s)) : c = 1 := by
  obtain ⟨P,hP,hP'⟩ := hu
  unfold Along at hP
  let L : Unit → LinePoly k := fun _ => C c * X ()
  have h (i : Idx n) : bind₁ P (F i) = bind₁ L (P i) := by
    apply MvPolynomial.funext
    intro s
    rw [eval_bind,eval_bind,hP]
    simp only [hP,hf,hc,L,map_mul,eval_C,eval_X]
  have hbase : (fun j => eval 0 (P j)) = base k n := by
    funext j
    rw [hP,show (0 : Unit → k) () = 0 from rfl,h0]
    rfl
  have hL : (fun j => eval 0 (L j)) = 0 := by ext; simp [L]
  have hL' : (fun j => jet (0 : Unit → k) 1 (L j)) = c • (1 : Unit → k) := by
    ext
    simp [L,jet_mul,jet_C,jet_X]
  have hw (i : Idx n) : dir A i = c * dir A i := by
    have z := congrArg (jet (0 : Unit → k) 1) (h i)
    rw [jet_bind,jet_bind,hbase,funext hP',hj,hL,hL'] at z
    change dir A i = jetL 0 (P i) (c • (1 : Unit → k)) at z
    rw [map_smul] at z
    change dir A i = c * jet (0 : Unit → k) 1 (P i) at z
    rwa [hP'] at z
  by_contra hne
  apply ha
  ext i j
  have z : A i j = c * A i j := hw (true,i,j)
  by_contra hz
  exact hne (mul_right_cancel₀ hz (z.symm.trans (one_mul _).symm))

/-- Comparing the positive coordinate avoids assuming that c is nonzero. -/
theorem opposite [Infinite k] (e : G →* G) (hb : ∀ z, e (b z) = b z)
    (hu : ∀ s, e (U s) = U s) (c : k) (hv : ∀ t, e (V t) = V (c*t))
    (hx : ∀ (s t : k) (z : kˣ), z.val = 1 + s*t → U s * V t = V (t/z.val) * b z * U (s/z.val))
    (hq : ∀ (s t u v : k) (z z' : kˣ), V s * b z * U t = V u * b z' * U v → t = v) :
    c = 1 := by
  classical
  obtain ⟨s,hs⟩ := Finset.exists_notMem ({-1,-c⁻¹,0} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  have hz : 1 + s ≠ 0 := fun h => hs.1 (eq_neg_of_add_eq_zero_right h)
  have hw : 1 + s*c ≠ 0 := by
    by_cases hc : c = 0
    · simp [hc]
    intro h
    apply hs.2.1
    have hm := eq_neg_of_add_eq_zero_right h
    calc
      s = (s*c)*c⁻¹ := by field_simp
      _ = _ := by rw [hm,neg_mul,one_mul]
  have he := congrArg e (hx s 1 (Units.mk0 _ hz) (by simp))
  simp only [map_mul,hu,hv,hb,mul_one] at he
  have eq := (hx s c (Units.mk0 _ hw) rfl).symm.trans he
  have hdiv := hq _ _ _ _ _ _ eq
  have hmul := (div_eq_div_iff hw hz).mp hdiv
  have hs0 := hs.2.2
  have hh : s = s*c := add_left_cancel (mul_left_cancel₀ hs0 hmul)
  exact mul_left_cancel₀ hs0 (hh.symm.trans (mul_one s).symm)

def TSet (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) : Set G :=
  {m | ∃ t : Fin r → kˣ, m.val.val = tor w t}

structure PairData (T : Set G) (U V : k → G) (b : kˣ → G) (A : Sq k n) : Prop where
  pos : Ray T U
  neg : Ray T V
  start : Initial U A
  torus : ∀ z, b z ∈ T
  exchange : ∀ (s t : k) (z : kˣ), z.val = 1 + s*t → U s * V t = V (t/z.val) * b z * U (s/z.val)
  readpos : ∀ (s t u v : k) (z z' : kˣ), V s * b z * U t = V u * b z' * U v → t = v

def generators (T : Set G) (Δ : Finset (Xr r)) (u v : Xr r → k → G) : Set G :=
  {m | m ∈ T ∨ ∃ x ∈ Δ, ∃ s, m = u x s ∨ m = v x s}

/-- Density in matrix coordinates is sufficient. No abstract generation is required. -/
def DenseGenerators (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) (Δ : Finset (Xr r))
    (p : Xr r → Sq k n) :=
  ∃ (u v : Xr r → k → G) (d : Xr r → kˣ → G),
    (∀ x ∈ Δ, PairData (TSet G w) (u x) (v x) (d x) (p x)) ∧
    ∀ P : MP k n, (∀ m ∈ Subgroup.closure (generators (TSet G w) Δ u v),
      eval (point m.val) P = 0) → ∀ m : G, eval (point m.val) P = 0

theorem rigidity [Infinite k] (hp : ∀ x ∈ Δ, pinning G w x (p x))
    (hd : DenseGenerators G w Δ p) : Rigid G w Δ p := by
  obtain ⟨u,v,d,hdata,hdense⟩ := hd
  rintro e ⟨ht,F,hf,hj⟩
  have ht' (m : G) (hm : m ∈ TSet G w) : e m = m := by
    obtain ⟨t,htm⟩ := hm
    apply Subtype.ext
    apply Units.ext
    rw [ht m t htm]
    exact htm.symm
  have hpair (x) (hx : x ∈ Δ) : (∀ s, e (u x s) = u x s) ∧ (∀ s, e (v x s) = v x s) := by
    have H := hdata x hx
    obtain ⟨a,ha⟩ := ray_scalar H.pos e ht' F hf
    obtain ⟨c,hc⟩ := ray_scalar H.neg e ht' F hf
    have h1 := scalar_one (hp x hx).1 H.pos.zero H.start e F hf (hj x hx) a ha
    have hpos : ∀ s, e (u x s) = u x s := by simpa only [h1,one_mul] using ha
    have h2 := opposite e (fun z => ht' _ (H.torus z)) hpos c hc H.exchange H.readpos
    exact ⟨hpos,by simpa only [h2,one_mul] using hc⟩
  have hgen (m : G) (hm : m ∈ Subgroup.closure (generators (TSet G w) Δ u v)) : e m = m := by
    refine Subgroup.closure_induction (p := fun m _ => e m = m) ?_ (map_one e) ?_ ?_ hm
    · rintro y (hy|⟨x,hx,s,rfl|rfl⟩)
      · exact ht' y hy
      · exact (hpair x hx).1 s
      · exact (hpair x hx).2 s
    · intro a b _ _ ha hb
      rw [map_mul,ha,hb]
    · intro a _ ha
      rw [map_inv,ha]
  intro m
  apply Subtype.ext
  apply Units.ext
  ext i j
  have hz := hdense (F (true,i,j) - X (true,i,j)) (by
    intro y hy
    rw [map_sub,hf,hgen y hy,eval_X,sub_self]) m
  rw [map_sub,hf,eval_X,sub_eq_zero] at hz
  exact hz

/-- Sufficient geometric criteria, without endomorphism or automorphism assumptions. -/
def GeometricStep (R : Finset (Xr r × Xr r)) (Δ : Finset (Xr r)) (B : LAut r) :=
  (∀ x ∈ Δ, B x ∈ Δ) ∧ (∀ x ∈ Δ, B⁻¹ x ∈ Δ) ∧
  ∀ (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (H : Subgroup (Sq K m)ˣ)
    (v : Fin m → Xr r), 0 < m → Model H v R →
    Lines H v Δ ∧ ∀ q : Xr r → Sq K m, (∀ x ∈ Δ, pinning H v x (q x)) →
      ChartFor H v Δ q B ∧ ChartFor H v Δ q B⁻¹ ∧ DenseGenerators H v Δ q

theorem to_open {B : LAut r} {R : Finset (Xr r × Xr r)} (step : GeometricStep R Δ B) : OpenStep R Δ B := by
  refine ⟨step.1,step.2.1,?_⟩
  intro K fld alg m H v hm hH
  obtain ⟨hl,hw⟩ := step.2.2 K m H v hm hH
  refine ⟨hl,?_⟩
  intro q hq
  obtain ⟨hf,hi,hd⟩ := hw q hq
  exact ⟨hf,hi,rigidity hq hd⟩

/-- A single forward rational rule suffices, independently for each pair of lattice maps. -/
def OneStep (R : Finset (Xr r × Xr r)) (Δ : Finset (Xr r)) (B : LAut r) :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (H : Subgroup (Sq K m)ˣ)
    (v : Fin m → Xr r), 0 < m → Model H v R →
    Lines H v Δ ∧ ∀ q : Xr r → Sq K m, (∀ x ∈ Δ, pinning H v x (q x)) →
      ChartFor H v Δ q B ∧ DenseGenerators H v Δ q

theorem combine {R : Finset (Xr r × Xr r)} {B : LAut r}
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (ht : ∀ x ∈ Δ, B⁻¹ x ∈ Δ)
    (hf : OneStep R Δ B) (hi : OneStep R Δ B⁻¹) : GeometricStep R Δ B := by
  refine ⟨hs,ht,?_⟩
  intro K fld alg m H v hm hH
  obtain ⟨hl,hw⟩ := hf K m H v hm hH
  refine ⟨hl,?_⟩
  intro q hq
  obtain ⟨hp,hd⟩ := hw q hq
  exact ⟨hp,((hi K m H v hm hH).2 q hq).1,hd⟩

def Geometry : Prop := by
  classical
  exact ∀ (r : ℕ) (D : Finset (Xr r × Xr r)) (h : Xr r) (B C : LAut r),
    let pos := D.filter fun u => 0 < PinCheck.dot u.1 h
    let simples := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    (∀ x ∈ D, PinCheck.dot x.1 h ≠ 0) →
    (∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y) →
    (∀ x y, ((B x,C y) ∈ D ↔ (x,y) ∈ D) ∧
      ((B x,C y) ∈ pos ↔ (x,y) ∈ pos)) →
    OneStep D (simples.image Prod.fst) B ∧
    OneStep (D.image Prod.swap) (simples.image Prod.snd) C

theorem to_criterion (h : Geometry) : OpenCriterion := by
  classical
  intro r D v B C pos simples hreg hp hs
  have hpi (x y) : PinCheck.dot (B⁻¹ x) (C⁻¹ y) = PinCheck.dot x y := by
    have eq := hp (B⁻¹ x) (C⁻¹ y)
    erw [B.apply_symm_apply,C.apply_symm_apply] at eq
    exact eq.symm
  have hsi (x y) : ((B⁻¹ x,C⁻¹ y) ∈ D ↔ (x,y) ∈ D) ∧
      ((B⁻¹ x,C⁻¹ y) ∈ pos ↔ (x,y) ∈ pos) := by
    have eq := hs (B⁻¹ x) (C⁻¹ y)
    erw [B.apply_symm_apply,C.apply_symm_apply] at eq
    exact ⟨eq.1.symm,eq.2.symm⟩
  obtain ⟨hd,hc⟩ := h r D v B C hreg hp hs
  obtain ⟨hi,hj⟩ := h r D v B⁻¹ C⁻¹ hreg hpi hsi
  have simple (x y) : (B x,C y) ∈ simples ↔ (x,y) ∈ simples := by
    simp only [simples,Finset.mem_filter,show (B x,C y) ∈ pos ↔ (x,y) ∈ pos from (hs x y).2]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro z ⟨s,u⟩ hs' ⟨t,a⟩ ht' he
      apply z _ ((hs s u).2.mpr hs') _ ((hs t a).2.mpr ht')
      change x = s+t at he
      change B x = B s+B t
      rw [he,map_add]
    · rintro z ⟨s,u⟩ hs' ⟨t,a⟩ ht' he
      apply z _ ((hsi s u).2.mpr hs') _ ((hsi t a).2.mpr ht')
      change B x = s+t at he
      change x = B⁻¹ s+B⁻¹ t
      rw [← map_add, ← he]
      exact (B.symm_apply_apply x).symm
  have simple' (x y) (hxy : (x,y) ∈ simples) : (B⁻¹ x,C⁻¹ y) ∈ simples := by
    apply (simple _ _).mp
    erw [B.apply_symm_apply,C.apply_symm_apply]
    exact hxy
  constructor
  · refine to_open (combine ?_ ?_ hd hi)
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(B i,C j),(simple i j).mpr hu,rfl⟩
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(B⁻¹ i,C⁻¹ j),simple' i j hu,rfl⟩
  · refine to_open (combine ?_ ?_ hc hj)
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(B i,C j),(simple i j).mpr hu,rfl⟩
    · intro x hx
      obtain ⟨⟨i,j⟩,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(B⁻¹ i,C⁻¹ j),simple' i j hu,rfl⟩

/-- Conditional reduction to rank-one data and one forward chart for each lattice pair. -/
theorem from_geometry (h : Geometry) : PinOpen.Target := PinOpen.from_charts (to_criterion h)

end
end PinRigidity



namespace PinGraph
noncomputable section
open MvPolynomial Orbit4 PinnedJet PinBundle PinOpen PinnedPatch PinLocal PinRigidity
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
variable {w : Fin n → Xr r} {Δ : Finset (Xr r)} {p : Xr r → Sq k n}
variable {B : LAut r} {R : Finset (Xr r × Xr r)}

section
variable {A : Type} [Group A]

def fiber (J : Subgroup (A × A)) : Subgroup A where
  carrier := {y | (1,y) ∈ J}
  one_mem' := J.one_mem
  mul_mem' := by
    intro x y hx hy
    change (1,x) ∈ J at hx
    change (1,y) ∈ J at hy
    change (1,x*y) ∈ J
    simpa using J.mul_mem hx hy
  inv_mem' := by
    intro x hx
    change (1,x) ∈ J at hx
    change (1,x⁻¹) ∈ J
    simpa using J.inv_mem hx

theorem fiber_normal (J : Subgroup (A × A)) (hs : ∀ y : A, ∃ x, (x,y) ∈ J) :
    (fiber J).Normal := by
  constructor
  intro x hx y
  obtain ⟨z,hz⟩ := hs y
  change (1,x) ∈ J at hx
  change (1,y*x*y⁻¹) ∈ J
  simpa using J.mul_mem (J.mul_mem hz hx) (J.inv_mem hz)

theorem single (J : Subgroup (A × A)) (h : fiber J = ⊥)
    {x y z : A} (hy : (x,y) ∈ J) (hz : (x,z) ∈ J) : y = z := by
  have hh : y⁻¹*z ∈ fiber J := by
    change (1,y⁻¹*z) ∈ J
    simpa using J.mul_mem (J.inv_mem hy) hz
  rw [h,Subgroup.mem_bot,inv_mul_eq_one] at hh
  exact hh

theorem total_right (J : Subgroup (A × A)) {S : Set A} (hs : Thick S)
    (hp : ∀ y ∈ S, ∃ x, (x,y) ∈ J) : ∀ y, ∃ x, (x,y) ∈ J := by
  intro y
  obtain ⟨u,hu,hy,_⟩ := hs y 1 1
  obtain ⟨a,ha⟩ := hp u hu
  obtain ⟨b,hb⟩ := hp _ hy
  exact ⟨b*a⁻¹,by simpa using J.mul_mem hb (J.inv_mem ha)⟩
end

/-- The graph is required to have unipotent vertical fiber, not a trivial one. -/
theorem fiber_trivial (h : Model G w R) (J : Subgroup (G × G))
    (ht : ∃ t : MP k n, (principal G t).Nonempty ∧ ∀ y ∈ principal G t, ∃ x, (x,y) ∈ J)
    (hu : ∀ y : G, (1,y) ∈ J → (y.val.val-1)^n = 0) : fiber J = ⊥ := by
  obtain ⟨t,ht,hp⟩ := ht
  exact h.2.2.1 (fiber J) (fiber_normal J (total_right J (thick h.1 ht) hp)) hu

theorem jet_curve [Infinite k] {U V : k → G} {A D : Sq k n}
    (h0 : U 0 = 1) (hu : Initial U A) (hv : Initial V D)
    (F : Idx n → MP k n)
    (hf : ∀ s i, eval (point (U s).val) (F i) = point (V s).val i) :
    ∀ i, jet (base k n) (dir A) (F i) = dir D i := by
  obtain ⟨P,hP,hP'⟩ := hu
  obtain ⟨Q,hQ,hQ'⟩ := hv
  unfold Along at hP hQ
  have hbase : (fun j => eval 0 (P j)) = base k n := by
    funext j
    rw [hP,show (0 : Unit → k) () = 0 from rfl,h0]
    rfl
  intro i
  have h : bind₁ P (F i) = Q i := by
    apply MvPolynomial.funext
    intro s
    rw [eval_bind,hQ]
    simp only [hP,hf]
  have z := congrArg (jet (0 : Unit → k) 1) h
  rwa [jet_bind,hbase,funext hP',hQ'] at z

def Correspondence (G : Subgroup (Sq k n)ˣ) (w : Fin n → Xr r) (Δ : Finset (Xr r))
    (p : Xr r → Sq k n) (B : LAut r) :=
  ∃ J : Subgroup (G × G),
    (∃ t : MP k n, (principal G t).Nonempty ∧ ∀ y ∈ principal G t, ∃ x, (x,y) ∈ J) ∧
    (∀ y : G, (1,y) ∈ J → (y.val.val-1)^n = 0) ∧
    (∀ (m : G) (t : Fin r → kˣ), m.val.val = tor w t →
      ∃ u : G, (m,u) ∈ J ∧ u.val.val = tor (fun i => B⁻¹ (w i)) t) ∧
    (∀ x ∈ Δ, ∃ U V : k → G, U 0 = 1 ∧ Initial U (p x) ∧ Initial V (p (B x)) ∧
      ∀ s, (U s,V s) ∈ J) ∧
    ∃ (d : MP k n) (P : Idx n → MP k n), (principal G d).Nonempty ∧
      ∀ m ∈ principal G d, ∃ u : G, (m,u) ∈ J ∧ ∀ i, eval (point m.val) (P i) =
        eval (point m.val) d * point u.val i

theorem chart [IsAlgClosed k] (h : Model G w R) (hJ : Correspondence G w Δ p B) :
    ChartFor G w Δ p B := by
  classical
  obtain ⟨J,hs,hu,ht,hc,d,P,hd,hp⟩ := hJ
  have he {a b c : G} (h1 : (a,b) ∈ J) (h2 : (a,c) ∈ J) : b = c :=
    single J (fiber_trivial h J hs hu) h1 h2
  have total (x : G) : ∃ y, (x,y) ∈ J := by
    obtain ⟨z,hz,hxz,_⟩ := thick h.1 hd x 1 1
    obtain ⟨u,hu',_⟩ := hp z hz
    obtain ⟨v,hv,_⟩ := hp _ hxz
    exact ⟨v*u⁻¹,by simpa using J.mul_mem hv (J.inv_mem hu')⟩
  choose f hf using total
  let e : G →* G := {
    toFun := f
    map_one' := he (hf 1) J.one_mem
    map_mul' := fun x y => he (hf (x*y)) (J.mul_mem (hf x) (hf y)) }
  have hg (x : G) : (x,e x) ∈ J := hf x
  have ch : PinnedPatch.Chart e := by
    obtain ⟨a,ha⟩ := hd
    refine ⟨a,d,P,ha,?_⟩
    intro y hy i
    obtain ⟨u,hu',hP⟩ := hp y hy
    rw [he (hg y) hu']
    exact hP i
  obtain ⟨F,hF⟩ := global_poly h.2.1 e ch
  refine ⟨1,F,e,by simp,fun x _ y _ _ => map_mul e x y,?_,?_,?_⟩
  · intro m t hm
    obtain ⟨u,hmu,hut⟩ := ht m t hm
    refine ⟨?_,?_⟩
    · change eval (point m.val) (1 : MP k n) ≠ 0
      simp
    · rw [he (hg m) hmu]
      exact hut
  · intro m _ i
    rw [hF,map_one,one_mul]
  intro x hx i
  obtain ⟨U,V,h0,hU,hV,hUV⟩ := hc x hx
  have heq : ∀ s j, eval (point (U s).val) (F j) = point (V s).val j := by
    intro s j
    rw [hF,he (hg (U s)) (hUV s)]
  have h1 : jet (base k n) (dir (p x)) 1 = 0 := by
    simpa using jet_C (base k n) (dir (p x)) 1
  rw [h1,zero_mul,add_zero,map_one,one_mul]
  exact jet_curve h0 hU hV F heq i

def Need (R : Finset (Xr r × Xr r)) (Δ : Finset (Xr r)) (B : LAut r) :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (H : Subgroup (Sq K m)ˣ)
    (v : Fin m → Xr r), 0 < m → Model H v R →
    Lines H v Δ ∧ ∀ q : Xr r → Sq K m, (∀ x ∈ Δ, pinning H v x (q x)) →
      Correspondence H v Δ q B ∧ DenseGenerators H v Δ q

theorem to_step (h : Need R Δ B) : OneStep R Δ B := by
  intro K fld alg m H v hm hH
  obtain ⟨hl,hw⟩ := h K m H v hm hH
  refine ⟨hl,?_⟩
  intro q hq
  obtain ⟨hj,hd⟩ := hw q hq
  exact ⟨chart hH hj,hd⟩

def Criterion : Prop := by
  classical
  exact ∀ (r : ℕ) (D : Finset (Xr r × Xr r)) (h : Xr r) (B C : LAut r),
    let pos := D.filter fun u => 0 < PinCheck.dot u.1 h
    let simples := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    (∀ x ∈ D, PinCheck.dot x.1 h ≠ 0) →
    (∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y) →
    (∀ x y, ((B x,C y) ∈ D ↔ (x,y) ∈ D) ∧
      ((B x,C y) ∈ pos ↔ (x,y) ∈ pos)) →
    Need D (simples.image Prod.fst) B ∧
    Need (D.image Prod.swap) (simples.image Prod.snd) C

/-- A sufficient condition, not a proof of Criterion. -/
theorem from_graph (h : Criterion) : PinOpen.Target := by
  apply PinRigidity.from_geometry
  intro r D v B C pos simples hreg hp hs
  obtain ⟨hd,hc⟩ := h r D v B C hreg hp hs
  exact ⟨to_step hd,to_step hc⟩

end
end PinGraph
