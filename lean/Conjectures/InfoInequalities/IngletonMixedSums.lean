import Mathlib

/- Uniform-shift Ingleton scores and a mixed-sum test.

Source of context and inspiration for the use of differences and projections:
Singularitree, 18 December 2026, IngletonStrong.tex in the GitHub repository
Singularytree/ingleton-above-one-ninth, revision be6bf7dfaf150584273ae1f1ecca22be72f16211.
The four implications below are an independent derivation. We use pair-count
selection, remove the dimension-independent loss by amplification and recover
the stronger entropy bound by two relative-entropy comparisons. -/

namespace Spectrum

open Finset Real

open scoped Classical

noncomputable section

variable {Ω G J : Type} [Fintype Ω] [Fintype G]

abbrev size (α : Type) [Fintype α] : ℝ := (Fintype.card α : ℝ)

theorem size_pos (α : Type) [Fintype α] [Nonempty α] : 0 < size α :=
  Nat.cast_pos.mpr Fintype.card_pos

def law (f : Ω → G) (y : G) : ℝ := (#{x | f x = y} : ℝ) / size Ω

theorem integrate (f : Ω → G) (g : G → ℝ) :
    ∑ y, law f y * g y = (∑ x, g (f x)) / size Ω := by
  rw [← sum_fiberwise univ f (fun x => g (f x)), sum_div]
  apply sum_congr rfl
  intro y _
  have e : (∑ x ∈ univ.filter (fun x => f x = y), g (f x)) =
      ∑ _x ∈ univ.filter (fun x => f x = y), g y :=
    sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2
  rw [e,sum_const,nsmul_eq_mul,law,div_mul_eq_mul_div]

theorem probability [Nonempty Ω] (f : Ω → G) :
    (∀ x, 0 ≤ law f x) ∧ ∑ x, law f x = 1 := by
  refine ⟨fun x => by unfold law size; positivity, ?_⟩
  simpa only [mul_one,sum_const,card_univ,nsmul_eq_mul,
    div_self (size_pos Ω).ne'] using integrate f (fun _ => 1)

variable [Fintype J]

variable {E : Type} [Fintype E]

def count (f : E → G) := Fintype.card (Set.range f)

omit [Fintype G] in

theorem count_pos [Nonempty E] (f : E → G) : 0 < count f := Fintype.card_pos

abbrev denom (m r : ℕ) := 4*m + 2*r

abbrev degree (m r : ℕ) := 10*m + 6*r

abbrev arm (m r : ℕ) := 8*m + 4*r

abbrev extra (_m r : ℕ) := 2*r

abbrev inside (m r : ℕ) := 10*m + 4*r

def Restricted (F : Type) [Field F] (m r : ℕ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [AddCommGroup B] [Module F B]
    (x y : A → B), Function.Injective (fun e => x e - y e) →
    (Fintype.card A)^(degree m r + m) ≤ (Fintype.card B)^m *
      (count x * count y)^(arm m r) * (count (fun e => x e + y e))^(denom m r)

theorem via_logs {m r : ℕ} [Nonempty E] [AddCommGroup G]
    (x y : E → G)
    (h : (denom m r : ℝ) *
      (3 * log (size E) - (2 * log (count x) + 2 * log (count y) +
        log (count (fun e => x e + y e)))) ≤ m * (log (size E) + log (size G))) :
    (Fintype.card E)^(degree m r + m) ≤ (Fintype.card G)^m *
      (count x * count y)^(arm m r) * (count (fun e => x e + y e))^(denom m r) := by
  have a : (0 : ℝ) < count x := Nat.cast_pos.mpr (count_pos x)
  have b : (0 : ℝ) < count y := Nat.cast_pos.mpr (count_pos y)
  have c : (0 : ℝ) < count (fun e => x e + y e) := Nat.cast_pos.mpr (count_pos _)
  have he := size_pos E
  have hg := size_pos G
  have key : (size E)^(degree m r + m) ≤ (size G)^m *
      ((count x : ℝ) * count y)^(arm m r) * (count (fun e => x e + y e) : ℝ)^(denom m r) := by
    refine (strictMonoOn_log.le_iff_le ?_ ?_).mp ?_
    · exact pow_pos he _
    · exact mul_pos (mul_pos (pow_pos hg _) (pow_pos (mul_pos a b) _)) (pow_pos c _)
    rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_mul a.ne' b.ne']
    unfold degree arm denom at *
    push_cast at h ⊢
    linarith only [h]
  unfold size at key
  exact_mod_cast key

end

end Spectrum

namespace Spectrum

open Finset

open scoped Classical

noncomputable section

variable {E G K J : Type} [Fintype E] [Fintype G] [Fintype K]

variable (F : Type) [Field F] [AddCommGroup G] [Module F G] [AddCommGroup K] [Module F K]

section

omit [Fintype G]

variable [Fintype (G →ₗ[F] K)]

theorem hit_bound {u : G} (hu : u ≠ 0) :
    Finset.card (univ.filter (fun L : G →ₗ[F] K => L u = 0)) * Fintype.card K ≤ Fintype.card (G →ₗ[F] K) := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one F hu
  let S := univ.filter (fun L : G →ₗ[F] K => L u = 0)
  let lift : S × K → (G →ₗ[F] K) := fun p => p.1.val + φ.smulRight p.2
  have h : ∀ p, lift p u = p.2 := by
    intro p
    rw [show lift p = _ from rfl,LinearMap.add_apply,LinearMap.smulRight_apply,hφ,one_smul,
      (mem_filter.mp p.1.property).2,zero_add]
  have hi : Function.Injective lift := by
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    have eq : a = b := (h (x,a)).symm.trans ((congrArg (fun f : G →ₗ[F] K => f u) e).trans (h (y,b)))
    subst b
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  have t := Fintype.card_le_of_injective lift hi
  rw [Fintype.card_prod,Fintype.card_coe] at t
  exact t

theorem isolate (d : E → J) (x : E → G) (f : ℕ)
    (h : ∀ i j, d i = d j → x i = x j → i = j)
    (hf : ∀ a, #{i | d i = a} ≤ f) (hq : 2*f ≤ Fintype.card K) :
    ∃ (L : G →ₗ[F] K) (S : Finset E), Fintype.card E ≤ 2 * #S ∧
      ∀ i ∈ S, ∀ j ∈ S, d i = d j → L (x i) = L (x j) → i = j := by
  let P (i : E) := univ.filter (fun j => d j = d i ∧ j ≠ i)
  let Z (i j : E) := univ.filter (fun L : G →ₗ[F] K => L (x i - x j) = 0)
  let B (i : E) := (P i).biUnion (Z i)
  have b : ∀ i, 2 * #(B i) ≤ Fintype.card (G →ₗ[F] K) := by
    intro i
    have pi : #(P i) ≤ f := (card_le_card (fun j hj => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hj).2.1⟩)).trans (hf (d i))
    have sub : #(B i) * Fintype.card K ≤ f * Fintype.card (G →ₗ[F] K) := by
      calc
        _ ≤ (∑ j ∈ P i, #(Z i j)) * Fintype.card K := Nat.mul_le_mul_right _ card_biUnion_le
        _ ≤ ∑ _j ∈ P i, Fintype.card (G →ₗ[F] K) := by
          rw [sum_mul]
          apply sum_le_sum
          intro j hj
          obtain ⟨he,hn⟩ := (mem_filter.mp hj).2
          exact hit_bound F (sub_ne_zero.mpr (fun hx => hn (h _ _ he hx.symm)))
        _ ≤ _ := by
          rw [sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ pi
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := K))
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left 2 sub).trans
    rw [← mul_assoc, mul_comm (Fintype.card (G →ₗ[F] K))]
    exact Nat.mul_le_mul_right _ hq
  let D (L : G →ₗ[F] K) := univ.filter (fun i => L ∈ B i)
  have avg : ∑ L, 2 * #(D L) ≤ ∑ _L : G →ₗ[F] K, Fintype.card E := by
    have eq : ∑ L, #(D L) = ∑ i, #(B i) := by
      calc
        _ = ∑ L, ∑ i, if L ∈ B i then 1 else 0 := by simp [sum_boole,D]
        _ = _ := by rw [sum_comm]; simp
    rw [← mul_sum,eq,mul_sum,sum_const,card_univ,smul_eq_mul,mul_comm]
    simpa only [card_univ,smul_eq_mul] using
      sum_le_card_nsmul univ (fun i => 2 * #(B i)) _ (fun i _ => b i)
  obtain ⟨L,_,hL⟩ := exists_le_of_sum_le univ_nonempty avg
  refine ⟨L,(D L)ᶜ, by rw [card_compl]; omega, ?_⟩
  intro i hi j _ hd he
  by_contra ne
  apply mem_compl.mp hi
  refine mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨j, ?_, ?_⟩⟩
  · exact mem_filter.mpr ⟨mem_univ _, hd.symm,Ne.symm ne⟩
  · exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,he,sub_self]⟩

end

variable [Fintype F]

theorem window (f : ℕ) (h : 0 < f) :
    ∃ n : ℕ, 2*f ≤ Fintype.card (Fin n → F) ∧
      Fintype.card (Fin n → F) ≤ 2 * Fintype.card F * f := by
  have he : ∃ n : ℕ, 2*f ≤ (Fintype.card F)^n := by
    refine ⟨2*f, Nat.lt_two_pow_self.le.trans ?_⟩
    exact Nat.pow_le_pow_left Fintype.one_lt_card _
  let n := Nat.find he
  have lo : 2*f ≤ (Fintype.card F)^n := Nat.find_spec he
  refine ⟨n, ?_⟩
  rw [Fintype.card_fun,Fintype.card_fin]
  refine ⟨lo,?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro e
    rw [e,pow_zero] at lo
    omega)
  have ht : (Fintype.card F)^(n-1) < 2*f :=
    lt_of_not_ge (Nat.find_min he (Nat.sub_lt hn (by decide : 0 < 1)))
  calc
    _ = (Fintype.card F)^(n-1) * Fintype.card F := by
      rw [← pow_succ,Nat.sub_add_cancel hn]
    _ ≤ 2*f*Fintype.card F := Nat.mul_le_mul_right _ ht.le
    _ = _ := by ring

theorem slice (d : E → J) (x : E → G) (f : ℕ) (hf0 : 0 < f)
    (h : ∀ i j, d i = d j → x i = x j → i = j)
    (hf : ∀ a, #{i | d i = a} ≤ f) :
    ∃ (n : ℕ) (L : G →ₗ[F] (Fin n → F)) (S : Finset E),
      Fintype.card (Fin n → F) ≤ 2 * Fintype.card F * f ∧ Fintype.card E ≤ 2 * #S ∧
      ∀ i ∈ S, ∀ j ∈ S, d i = d j → L (x i) = L (x j) → i = j := by
  obtain ⟨n,hq,hq'⟩ := window F f hf0
  let : Fintype (G →ₗ[F] (Fin n → F)) :=
    Fintype.ofInjective (fun L : G →ₗ[F] (Fin n → F) => (L : G → Fin n → F))
      (fun _ _ e => LinearMap.ext (congrFun e))
  obtain ⟨L,S,hS,hs⟩ := isolate F d x f h hf hq
  exact ⟨n,L,S,hq',hS,hs⟩

omit [Fintype G] [Fintype K] [AddCommGroup G] [AddCommGroup K] [Module F K] [Module F G] in

theorem shrink {T : Type} [Fintype T] (x : E → G) (y : T → K) (g : G → K)
    (h : ∀ j, ∃ i, g (x i) = y j) : count y ≤ count x := by
  let f : Set.range x → K := fun i => g i.val
  have s : Set.range y ⊆ Set.range f := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,e⟩ := h j
    exact ⟨Set.rangeFactorization x i,e⟩
  exact (Fintype.card_le_of_injective (Set.inclusion s)
    (Set.inclusion_injective s)).trans (Fintype.card_range_le f)

def allowance (q m r : ℕ) := 2^(degree m r + m) * (2*q)^m

theorem direct {m r : ℕ} (cap : Restricted F m r) [Nonempty E] (x y : E → G)
    (hd : Function.Injective (fun e => x e - y e)) :
    (Fintype.card E)^(degree m r) ≤ allowance (Fintype.card F) m r *
      (count x * count y)^(arm m r) * (count (fun e => x e + y e))^(denom m r) := by
  let d := fun e => x e - y e
  obtain ⟨n,L,S,hq,hS,hL⟩ := slice F (fun _ : E => ()) d (Fintype.card E)
    Fintype.card_pos (fun _ _ _ h => hd h) (fun _ => card_le_univ _)
  let X := fun i : S => L (x i.val)
  let Y := fun i : S => L (y i.val)
  have hi : Function.Injective (fun i => X i - Y i) := by
    intro a b e
    apply Subtype.ext
    apply hL _ a.property _ b.property rfl
    dsimp only [d]
    rw [map_sub,map_sub]
    exact e
  have hx : count X ≤ count x := shrink x X L (fun i => ⟨i.val,rfl⟩)
  have hy : count Y ≤ count y := shrink y Y L (fun i => ⟨i.val,rfl⟩)
  have hz : count (fun i => X i + Y i) ≤ count (fun i => x i + y i) :=
    shrink _ _ L (fun i => ⟨i.val, map_add L _ _⟩)
  rw [← Fintype.card_coe] at hS
  have ht : 0 < Fintype.card E := Fintype.card_pos
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have key := cap _ _ X Y hi
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ht m)
  rw [← pow_add]
  calc
    _ ≤ (2 * Fintype.card S) ^ (degree m r + m) := Nat.pow_le_pow_left hS _
    _ ≤ 2^(degree m r + m) * ((2 * Fintype.card F * Fintype.card E)^m *
        (count x * count y)^(arm m r) * (count (fun e => x e + y e))^(denom m r)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (key.trans (by gcongr))
    _ = _ := by rw [mul_pow (2 * Fintype.card F)]; unfold allowance; ring

end

end Spectrum

namespace Spectrum

open Finset

open scoped Classical

noncomputable section

section

variable {E J : Type} [Fintype E] [Fintype J]

def cells (g : E → J) (j : J) := univ.filter (fun i => g i = j)

omit [Fintype J] in

theorem cell_value {g : E → J} {j : J} {i : E} (hi : i ∈ cells g j) : g i = j :=
  (mem_filter.mp hi).2

def mass (g : E → J) (j : J) : ℝ := (#(cells g j) : ℝ) / size E

omit [Fintype J] in

theorem mass_pos (g : E → J) (j : J) : 0 ≤ mass g j := by
  unfold mass size
  positivity

theorem mass_total [Nonempty E] (g : E → J) : ∑ j, mass g j = 1 := by
  exact (probability g).2

omit [Fintype J] in

theorem load [Nonempty E] {T : Type} [Fintype T] [Nonempty T]
    (g : E → J) (z : T → J) (j : J) (h : mass z j ≤ 4 * mass g j) :
    Finset.card (cells z j) * Fintype.card E ≤ 4 * #(cells g j) * Fintype.card T := by
  unfold mass at h
  rw [← mul_div_assoc] at h
  have t := (div_le_div_iff₀ (size_pos T) (size_pos E)).mp h
  unfold size at t
  exact_mod_cast t

theorem pick [Nonempty E] [Nonempty J]
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    (g : E → J) (a : A → J) (b : B → J) (c : C → J) :
    ∃ j : J,
      Fintype.card E ≤ 4 * #(cells g j) * Fintype.card J ∧
      Finset.card (cells a j) * Fintype.card E ≤ 4 * #(cells g j) * Fintype.card A ∧
      Finset.card (cells b j) * Fintype.card E ≤ 4 * #(cells g j) * Fintype.card B ∧
      Finset.card (cells c j) * Fintype.card E ≤ 4 * #(cells g j) * Fintype.card C := by
  have avg : ∑ j, (mass a j + mass b j + mass c j + mass id j) ≤
      ∑ j, 4 * mass g j := by
    rw [← mul_sum]
    norm_num only [sum_add_distrib,mass_total]
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty avg
  have ha := mass_pos a j
  have hb := mass_pos b j
  have hc := mass_pos c j
  have hi := mass_pos id j
  have hu := load g id j (by linarith only [ha,hb,hc,hj])
  have one : cells id j = {j} := by ext; simp [cells]
  rw [one,card_singleton,one_mul] at hu
  exact ⟨j,hu,load g a j (by linarith only [hb,hc,hi,hj]),
    load g b j (by linarith only [ha,hc,hi,hj]),
    load g c j (by linarith only [ha,hb,hi,hj])⟩

omit [Fintype J] in

theorem pack_cell {A : Type} [Fintype A] (f : E → J) (j : J) (g : A → E)
    (hg : Function.Injective g) (h : ∀ a, f (g a) = j) :
    Fintype.card A ≤ #(cells f j) := by
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective (fun a => (⟨g a,mem_filter.mpr ⟨mem_univ _,h a⟩⟩ : cells f j))
    (fun _ _ e => hg (congrArg Subtype.val e))

end

theorem weave (m r T t q a b c x y z : ℕ)
    (hu : T ≤ 4 * t * (q*q))
    (hab : a*b*T ≤ 4 * t * (x*y)) (hac : a*c*T ≤ 4 * t * (x*z))
    (hbc : b*c*T ≤ 4 * t * (y*z)) :
    (a*b)^(arm m r) * c^(denom m r) * T^(degree m r) ≤
    (4*t)^(degree m r) * q^(extra m r) * (x*y)^(arm m r) * z^(denom m r) := by
  let i := 6*m+3*r
  let j := 2*m+r
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_left hab i) (Nat.pow_le_pow_left hac j))
    (Nat.pow_le_pow_left hbc j)) (Nat.pow_le_pow_left hu r)
  convert h using 1 <;>
    simp only [mul_pow,← pow_add, i,j,arm,denom,degree,extra] <;> ring

section

variable {E G K J : Type} [Fintype E]

theorem pair_cell (x y : E → G) (L : G → K) (op : K → K → J) (c : J) (S : Finset E)
    (h : ∀ i ∈ S, ∀ j ∈ S, op (L (x i)) (L (y j)) = c) :
    count (fun i : S => x i.val) * count (fun j : S => y j.val) ≤
      Finset.card (cells (fun p : Set.range x × Set.range y => op (L p.1.val) (L p.2.val)) c) := by
  let u := @Subtype.val E (· ∈ S)
  have hx := Set.range_comp_subset_range u x
  have hy := Set.range_comp_subset_range u y
  have b := (Set.inclusion_injective hx).prodMap (Set.inclusion_injective hy)
  have t := pack_cell (fun p : Set.range x × Set.range y => op (L p.1.val) (L p.2.val)) c _ b
    (by
      rintro ⟨⟨_,i,rfl⟩,⟨_,j,rfl⟩⟩
      exact h _ i.property _ j.property)
  rw [Fintype.card_prod] at t
  exact t

end

variable {E G K F : Type} [Fintype E] [Nonempty E] [Fintype G] [Fintype K]

variable [Field F] [Fintype F] [AddCommGroup G] [Module F G] [AddCommGroup K] [Module F K]

omit [Fintype G] [Fintype F] in

theorem colour (x y : E → G) (L : G →ₗ[F] K) (m r : ℕ) :
    ∃ S : Finset E, S.Nonempty ∧
      (∀ a ∈ S, ∀ b ∈ S, L (x a) = L (x b)) ∧
      (count (fun i : S => x i.val) * count (fun i : S => y i.val))^(arm m r) *
        (count (fun i : S => x i.val + y i.val))^(denom m r) * (Fintype.card E)^(degree m r) ≤
      (4*#S)^(degree m r) * (Fintype.card K)^(extra m r) *
        (count x * count y)^(arm m r) * (count (fun e => x e + y e))^(denom m r) := by
  let z := fun e => x e + y e
  let g := fun e => (L (x e), L (y e))
  obtain ⟨c,hu,hab,hac,hbc⟩ := pick g
    (fun p : Set.range x × Set.range y => (L p.1.val,L p.2.val))
    (fun p : Set.range x × Set.range z => (L p.1.val,L p.2.val - L p.1.val))
    (fun p : Set.range y × Set.range z => (L p.2.val - L p.1.val,L p.1.val))
  let S := cells g c
  have ne : S.Nonempty := by
    by_contra e
    rw [show #(cells g c) = 0 from card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp e),
      mul_zero,zero_mul] at hu
    exact (not_lt.mpr hu) Fintype.card_pos
  have hx : ∀ i ∈ S, L (x i) = c.1 :=
    fun i hi => congrArg Prod.fst (cell_value (g := g) (j := c) hi)
  have hy : ∀ i ∈ S, L (y i) = c.2 :=
    fun i hi => congrArg Prod.snd (cell_value (g := g) (j := c) hi)
  have hz : ∀ i ∈ S, L (z i) = c.1 + c.2 :=
    fun i hi => by rw [show z i = _ from rfl,map_add,hx _ hi,hy _ hi]
  refine ⟨S,ne,fun a ha b hb => (hx a ha).trans (hx b hb).symm, ?_⟩
  rw [Fintype.card_prod] at hu hab hac hbc
  apply weave m r
  · exact hu
  · have h := pair_cell x y L Prod.mk c S (fun i hi j hj => Prod.ext (hx i hi) (hy j hj))
    exact (Nat.mul_le_mul_right _ h).trans hab
  · have h := pair_cell x z L (fun u v => (u,v-u)) c S (by
      intro i hi j hj
      rw [hx i hi,hz j hj,add_sub_cancel_left])
    exact (Nat.mul_le_mul_right _ h).trans hac
  · have h := pair_cell y z L (fun u v => (v-u,u)) c S (by
      intro i hi j hj
      rw [hy i hi,hz j hj,add_sub_cancel_right])
    exact (Nat.mul_le_mul_right _ h).trans hbc

def loss (q m r : ℕ) :=
  8^(degree m r) * allowance q m r * (2*q)^(extra m r)

theorem combine (m r p n q f t a b x y : ℕ) (ht : 0 < t) (hn : n ≤ 2*q)
    (ha : t^(degree m r) ≤ allowance p m r * a * b)
    (hb : a * b * q^(degree m r) ≤
      (4*t)^(degree m r) * (2*p*f)^(extra m r) * x * y) :
    n^(degree m r) ≤ loss p m r * f^(extra m r) * x * y := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ht (degree m r))
  calc
    _ ≤ allowance p m r * a * b * (2*q)^(degree m r) :=
      Nat.mul_le_mul ha (Nat.pow_le_pow_left hn _)
    _ = allowance p m r * 2^(degree m r) * (a * b * q^(degree m r)) := by
      rw [mul_pow]; ring
    _ ≤ allowance p m r * 2^(degree m r) *
        ((4*t)^(degree m r) * (2*p*f)^(extra m r) * x * y) := Nat.mul_le_mul_left _ hb
    _ = _ := by
      unfold loss
      rw [show 8 = 2*4 by decide]
      simp only [mul_pow]
      ring

theorem graph {m r : ℕ} (cap : Restricted F m r) (x y : E → G)
    (hi : ∀ i j, x i = x j → y i = y j → i = j) (f : ℕ)
    (hf : ∀ a, #(cells (fun i => x i - y i) a) ≤ f) :
    (Fintype.card E)^(degree m r) ≤ loss (Fintype.card F) m r * f^(extra m r) *
      (count x * count y)^(arm m r) * (count (fun e => x e + y e))^(denom m r) := by
  let d := fun i => x i - y i
  have hf₀ : 0 < f := by
    obtain ⟨i⟩ := (inferInstance : Nonempty E)
    apply lt_of_lt_of_le _ (hf (d i))
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he : ∀ i j, d i = d j → x i = x j → i = j := by
    intro i j h e
    apply hi i j e
    unfold d at h
    rw [e] at h
    exact sub_right_injective h
  obtain ⟨n,L,S,hL,hS,hs⟩ := slice F d x f hf₀ he hf
  rw [← Fintype.card_coe] at hS
  have hE : 0 < Fintype.card E := Fintype.card_pos
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  let X := fun i : S => x i.val
  let Y := fun i : S => y i.val
  obtain ⟨T,ht,hc,h⟩ := colour X Y L m r
  have : Nonempty T := ht.to_subtype
  let U := fun i : T => X i.val
  let Z := fun i : T => Y i.val
  have hD : Function.Injective (fun i => U i - Z i) := by
    intro i j e
    apply Subtype.ext
    apply Subtype.ext
    exact hs _ i.val.property _ j.val.property e (hc _ i.property _ j.property)
  have hx : count X ≤ count x := shrink x X id (fun i => ⟨i.val,rfl⟩)
  have hy : count Y ≤ count y := shrink y Y id (fun i => ⟨i.val,rfl⟩)
  have hz : count (fun i => X i + Y i) ≤ count (fun i => x i + y i) :=
    shrink _ _ id (fun i => ⟨i.val,rfl⟩)
  have h₁ := direct F cap U Z hD
  rw [Fintype.card_coe] at h₁
  apply combine m r _ _ _ _ _ _ _ _ _ (card_pos.mpr ht) hS h₁
  exact h.trans (by gcongr)

end

end Spectrum

namespace Spectrum

open Finset Filter

open scoped Classical

noncomputable section

theorem amplify (a b C : ℝ) (hb : 0 < b) (hC : 0 ≤ C) (k : ℕ)
    (h : ∀ n : ℕ, a^n ≤ C * ((n:ℝ)+1)^k * b^n) : a ≤ b := by
  by_contra! hn
  have hr := (one_lt_div hb).mpr hn
  have he := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul (C * 2^k)
  rw [mul_zero] at he
  obtain ⟨n,h₁,h₂⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (he.eventually (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)))).exists
  have en : (1 : ℝ) ≤ n := by exact_mod_cast h₁
  have ea : 0 < a := hb.trans hn
  rw [← mul_div_assoc,div_lt_one (by positivity),div_pow,lt_div_iff₀ (by positivity)] at h₂
  refine (not_lt.mpr (h n)) (lt_of_le_of_lt ?_ h₂)
  rw [mul_assoc C (2^k),← mul_pow]
  gcongr
  linarith

section

variable {E G : Type} [Fintype E] [Fintype G] {n : ℕ}

def weight (w : E → ℝ) (x : Fin n → E) := ∏ i, w (x i)

theorem weight_sum (w : E → ℝ) (n : ℕ) :
    ∑ x : Fin n → E, weight w x = (∑ e, w e)^n := by
  rw [show (∑ e, w e)^n = ∏ _i : Fin n, ∑ e, w e by simp,
    Fintype.prod_sum (κ := fun _ : Fin n => E) (fun _ e => w e)]
  rfl

omit [Fintype E] in

theorem weight_nn {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (x : Fin n → E) :
    0 ≤ weight w x := Finset.prod_nonneg fun _ _ => hw _

def census (x : Fin n → E) (e : E) : Fin (n+1) :=
  ⟨#(cells x e), Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using
    (card_le_univ (cells x e)))⟩

theorem by_census (w : E → ℝ) (x : Fin n → E) :
    weight w x = ∏ e, w e ^ ((census x e).val) := by
  rw [weight, ← prod_fiberwise univ x (fun i => w (x i))]
  apply prod_congr rfl
  intro e _
  change ∏ i ∈ cells x e, w (x i) = w e ^ #(cells x e)
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [cell_value hi]

theorem same (w : E → ℝ) {x y : Fin n → E} (e : census x = census y) :
    weight w x = weight w y := by
  rw [by_census,by_census w y,e]

theorem cells_sum (g : E → G) (w : E → ℝ) :
    (∑ j, ∑ i ∈ cells g j, w i) = ∑ i, w i := sum_fiberwise univ g w

theorem rich {w : E → ℝ} (hs : 0 < ∑ e, w e) (n : ℕ) :
    ∃ (S : Finset (Fin n → E)) (x : S), (∀ y : S, census y.val = census x.val) ∧
      0 < weight w x.val ∧
      (∑ e, w e)^n ≤ ((n:ℝ)+1)^Fintype.card E * (#S * weight w x.val) := by
  let J := E → Fin (n+1)
  let f : J → ℝ := fun j => ∑ y ∈ cells (@census E n) j, weight w y
  obtain ⟨j,_,hj⟩ := exists_max_image univ f univ_nonempty
  let S := cells (@census E n) j
  have htotal : (∑ e, w e)^n ≤ ((n:ℝ)+1)^Fintype.card E * f j := by
    rw [← weight_sum,← cells_sum (@census E n) (weight w)]
    change ∑ j, f j ≤ _
    have z := sum_le_card_nsmul univ f (f j) hj
    rw [card_univ,nsmul_eq_mul] at z
    simpa only [J,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using z
  have hp : 0 < f j := pos_of_mul_pos_right ((pow_pos hs n).trans_le htotal) (by positivity)
  have ex : ∃ x ∈ S, 0 < weight w x := by
    by_contra! h
    exact (not_lt.mpr (sum_nonpos h)) hp
  obtain ⟨x,hx,hp'⟩ := ex
  have hc : ∀ y : S, census y.val = census x :=
    fun y => (cell_value y.property).trans (cell_value hx).symm
  refine ⟨S,⟨x,hx⟩,hc,hp',?_⟩
  have eq : f j = #S * weight w x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun y hy => same w (hc ⟨y,hy⟩))
  rw [eq] at htotal
  exact htotal

omit [Fintype E] in

theorem prod_order {a b : E → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (S : Finset E) : ∏ i ∈ S, a i ≤ ∏ i ∈ S, b i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact mul_le_mul (hab i) ih (prod_nonneg fun j _ => ha j) ((ha i).trans (hab i))

theorem volume (g : E → G) (h : Function.Injective g) {w : G → ℝ}
    (hw : ∀ i, 0 ≤ w i) (q : ℝ) (hq : ∀ i, q = w (g i)) :
    size E * q ≤ ∑ i, w i := by
  calc
    _ = ∑ _ : E, q := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ z ∈ univ.image g, w z := by
      rw [sum_image h.injOn]
      exact sum_congr rfl (fun i _ => hq i)
    _ ≤ _ := sum_le_univ_sum_of_nonneg hw

theorem volume_range (g : E → G) {w : G → ℝ}
    (hw : ∀ i, 0 ≤ w i) (q : ℝ) (hq : ∀ i, q = w (g i)) :
    (count g : ℝ) * q ≤ ∑ i, w i := by
  apply volume (fun v : Set.range g => v.val) Subtype.val_injective hw
  rintro ⟨_,i,rfl⟩
  exact hq i

def sequence_map (x : E → G) (S : Finset (Fin n → E)) (i : S) : Fin n → G := x ∘ i.val

theorem output_size (S : Finset (Fin n → E)) (a : S)
    (hs : ∀ y : S, census y.val = census a.val) (x : E → G) {u : G → ℝ}
    (hu : ∀ i, 0 ≤ u i) {M : ℝ} (hm : ∑ i, u i ≤ M) :
    (count (sequence_map x S) : ℝ) * weight (u ∘ x) a.val ≤ M^n := by
  calc
    _ ≤ ∑ j : Fin n → G, weight u j := by
      apply volume_range _ (weight_nn hu)
      intro i
      exact same (u ∘ x) (hs i).symm
    _ ≤ _ := by
      rw [weight_sum]
      exact pow_le_pow_left₀ (sum_nonneg fun i _ => hu i) hm _

omit [Fintype G] in

theorem fibre_size (S : Finset (Fin n → E)) (a : S)
    (hs : ∀ y : S, census y.val = census a.val) (x : E → G) {u : E → ℝ}
    (hu : ∀ i, 0 ≤ u i) {M : ℝ} (hm : ∀ j, ∑ i ∈ cells x j, u i ≤ M)
    (d : Fin n → G) :
    (#(cells (sequence_map x S) d) : ℝ) * weight u a.val ≤ M^n := by
  let v := fun (i : Fin n) (e : E) => if x e = d i then u e else 0
  have hv : ∀ i e, 0 ≤ v i e := by intro i e; unfold v; split; exact hu _; exact le_rfl
  have hv' : ∀ i, ∑ e, v i e ≤ M := by
    intro i
    simpa only [v,cells,sum_filter] using hm (d i)
  rw [← Fintype.card_coe]
  calc
    _ ≤ ∑ j : Fin n → E, ∏ i, v i (j i) := by
      apply volume (fun t : cells (sequence_map x S) d => t.val.val)
        (fun _ _ e => Subtype.ext (Subtype.ext e))
        (fun _ => prod_nonneg fun _ _ => hv _ _)
      intro t
      rw [same u (hs t.val).symm]
      apply prod_congr rfl
      intro i _
      have he : x (t.val.val i) = d i := congrFun (cell_value t.property) i
      exact (ite_eq_left he).symm
    _ ≤ _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => E) v]
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        prod_order (fun i => sum_nonneg (fun e _ => hv i e)) hv' univ

end

structure Test {E G : Type} [Fintype E] [Fintype G] [AddCommGroup G]
    (m r : ℕ) (M : ℝ) (x y : E → G) (w : E → ℝ) where
  a : G → ℝ
  b : G → ℝ
  c : G → ℝ
  z : E → ℝ
  na : ∀ i, 0 ≤ a i
  nb : ∀ i, 0 ≤ b i
  nc : ∀ i, 0 ≤ c i
  nz : ∀ i, 0 ≤ z i
  nw : ∀ i, 0 ≤ w i
  ta : ∑ i, a i ≤ M
  tb : ∑ i, b i ≤ M
  tc : ∑ i, c i ≤ M
  tz : ∀ d, ∑ i ∈ cells (fun e => x e - y e) d, z i ≤ M
  point : ∀ i, (w i)^(degree m r) ≤
    (z i)^(extra m r) * (a (x i) * b (y i))^(arm m r) * (c (x i + y i))^(denom m r)

theorem account (m r : ℕ) (T q f A B C M w z a b c : ℝ)
    (ht : 0 ≤ T) (hq : 0 ≤ q) (hf : 0 ≤ f) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hz : 0 ≤ z) (hx : 0 ≤ a) (hy : 0 ≤ b) (hs : 0 ≤ c)
    (hg : T^(degree m r) ≤ q * f^(extra m r) * (A*B)^(arm m r) * C^(denom m r))
    (h : w^(degree m r) ≤ z^(extra m r) * (a*b)^(arm m r) * c^(denom m r))
    (hd : f*z ≤ M) (ex : A*a ≤ M) (ey : B*b ≤ M) (es : C*c ≤ M) :
    (T*w)^(degree m r) ≤ q * (M^2)^(degree m r) := by
  rw [mul_pow]
  calc
    _ ≤ (q * f^(extra m r) * (A*B)^(arm m r) * C^(denom m r)) *
        (z^(extra m r) * (a*b)^(arm m r) * c^(denom m r)) :=
      mul_le_mul_of_nonneg hg h (by positivity) (by positivity)
    _ = q * (f*z)^(extra m r) * ((A*a)*(B*b))^(arm m r) * (C*c)^(denom m r) := by
      simp only [mul_pow]
      ring
    _ ≤ q * M^(extra m r) * (M*M)^(arm m r) * M^(denom m r) := by gcongr
    _ = _ := by
      rw [← sq,← pow_mul,← pow_mul]
      simp only [mul_assoc,← pow_add]
      congr 2
      unfold denom extra arm degree
      omega

namespace Test

variable {E G : Type} [Fintype E] [Fintype G] [AddCommGroup G]

variable {m r : ℕ} {M : ℝ} {x y : E → G} {w : E → ℝ}

theorem product (t : Test m r M x y w) {n : ℕ} (u : Fin n → E) :
    (weight w u)^(degree m r) ≤ (weight t.z u)^(extra m r) *
      (weight (t.a ∘ x) u * weight (t.b ∘ y) u)^(arm m r) *
      (weight (fun i => t.c (x i + y i)) u)^(denom m r) := by
  have hh := prod_order (fun i => pow_nonneg (t.nw (u i)) (degree m r))
    (fun i => t.point (u i)) univ
  simpa only [prod_mul_distrib, prod_pow,Function.comp_apply,weight] using hh

variable (F : Type) [Field F] [Fintype F] [Module F G]

theorem block (t : Test m r M x y w) (cap : Restricted F m r) (hM : 0 < M)
    (hi : ∀ i j, x i = x j → y i = y j → i = j) {n : ℕ}
    (S : Finset (Fin n → E)) (u : S) (hs : ∀ v : S, census v.val = census u.val) :
    (#S * weight w u.val)^(degree m r) ≤
      (loss (Fintype.card F) m r : ℝ) * ((M^n)^2)^(degree m r) := by
  let X := sequence_map x S
  let Y := sequence_map y S
  let D := sequence_map (fun e => x e - y e) S
  let Z := sequence_map (fun e => x e + y e) S
  have : Nonempty S := ⟨u⟩
  have inj : ∀ i j, X i = X j → Y i = Y j → i = j := by
    intro i j hx hy
    exact Subtype.ext (funext fun k => hi _ _ (congrFun hx k) (congrFun hy k))
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun d => #(cells D d)) univ_nonempty
  let f := #(cells D a)
  have hg := graph (F := F) cap X Y inj f (fun d => ha d (mem_univ _))
  rw [Fintype.card_coe] at hg
  have hh : (#S : ℝ)^(degree m r) ≤ (loss (Fintype.card F) m r : ℝ) *
      (f : ℝ)^(extra m r) * ((count X : ℝ) * count Y)^(arm m r) *
      (count Z : ℝ)^(denom m r) := by
    exact_mod_cast hg
  exact account m r _ _ _ _ _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (weight_nn t.nz _)
    (weight_nn (fun i => t.na (x i)) _) (weight_nn (fun i => t.nb (y i)) _)
    (weight_nn (fun i => t.nc (x i + y i)) _) hh (t.product u.val)
    (fibre_size S u hs (fun e => x e - y e) t.nz t.tz a)
    (output_size S u hs x t.na t.ta) (output_size S u hs y t.nb t.tb)
    (output_size S u hs (fun e => x e + y e) t.nc t.tc)

theorem envelope (F : Type) [Field F] [Fintype F] [Module F G]
    (t : Test m r M x y w) (cap : Restricted F m r) (hm : 0 < denom m r) (hM : 0 < M)
    (hi : ∀ i j, x i = x j → y i = y j → i = j) :
    ∑ e, w e ≤ M^2 := by
  by_cases h : 0 < ∑ e, w e
  · have hd : 0 < degree m r := by unfold degree; unfold denom at hm; omega
    apply le_of_pow_le_pow_left₀ hd.ne' (sq_nonneg M)
    apply amplify _ _ (loss (Fintype.card F) m r) (by positivity) (by positivity)
      (Fintype.card E * degree m r)
    intro n
    obtain ⟨S,u,hs,hu,ht⟩ := rich h n
    have b := t.block F cap hM hi S u hs
    calc
      _ = ((∑ e, w e)^n)^(degree m r) := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ (((n:ℝ)+1)^Fintype.card E * (#S * weight w u.val))^(degree m r) :=
        pow_le_pow_left₀ (pow_pos h n).le ht _
      _ ≤ (((n:ℝ)+1)^Fintype.card E)^(degree m r) *
          ((loss (Fintype.card F) m r : ℝ) * ((M^n)^2)^(degree m r)) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by
        rw [← pow_mul,show ((M^n)^2)^(degree m r) = ((M^2)^(degree m r))^n by
          rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]; ring]
        ring
  exact (le_of_not_gt h).trans (sq_nonneg _)

end Test

end

end Spectrum

namespace Spectrum

open Finset Real

open scoped Classical

noncomputable section

def Prob {E : Type} [Fintype E] (p : E → ℝ) :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

section

variable {E G : Type} [Fintype E] [Fintype G] {p : E → ℝ}

def valH (p : E → ℝ) := -∑ i, p i * log (p i)

def marginal (p : E → ℝ) (v : E → G) (j : G) := ∑ i ∈ univ.filter (fun i => v i = j), p i

def info (p : E → ℝ) (v : E → G) := -∑ i, p i * log (marginal p v (v i))

theorem along (p : E → ℝ) (v : E → G) (u : G → ℝ) :
    ∑ i, p i * u (v i) = ∑ j, marginal p v j * u j := by
  rw [← sum_fiberwise univ v (fun i => p i * u (v i))]
  apply sum_congr rfl
  intro j _
  rw [marginal,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem Prob.push (hp : Prob p) (v : E → G) : Prob (marginal p v) :=
  ⟨fun _ => sum_nonneg (fun _ _ => hp.1 _),(sum_fiberwise univ v p).trans hp.2⟩

omit [Fintype G] in

theorem Prob.atom (hp : Prob p) (v : E → G) (i : E) : p i ≤ marginal p v (v i) :=
  single_le_sum (fun j _ => hp.1 j) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

omit [Fintype G] in

theorem Prob.entropy_le (hp : Prob p) (v : E → G) : info p v ≤ valH p := by
  apply neg_le_neg
  apply sum_le_sum
  intro i _
  rcases (hp.1 i).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (log_le_log he (hp.atom v i)) he.le

theorem Prob.compare (hp : Prob p) (q : E → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i ≤ 1)
    (h : ∀ i, 0 < p i → 0 < q i) :
    ∑ i, p i * log (q i) ≤ ∑ i, p i * log (p i) := by
  have hv : ∑ i, (p i * log (q i) - p i * log (p i)) ≤ ∑ i, (q i - p i) := by
    apply sum_le_sum
    intro i _
    rcases (hp.1 i).eq_or_lt with he|he
    · simp only [← he,zero_mul,sub_zero]
      exact hq i
    have a := log_le_sub_one_of_pos (div_pos (h i he) he)
    rw [log_div (h i he).ne' he.ne'] at a
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left a he.le).trans ?_
    rw [mul_sub,mul_div_cancel₀ _ he.ne',mul_one]
  rw [sum_sub_distrib,sum_sub_distrib,hp.2] at hv
  linarith only [hs,hv]

theorem Prob.cost (hp : Prob p) (v : E → G) (q : G → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i ≤ 1)
    (h : ∀ i, 0 < p i → 0 < q (v i)) :
    ∑ i, p i * log (q (v i)) ≤ -info p v := by
  have h' : ∀ j, 0 < marginal p v j → 0 < q j := by
    intro j hj
    by_contra! hn
    apply (not_le.mpr hj)
    apply sum_nonpos
    intro i hi
    by_contra! e
    exact (not_lt.mpr hn) ((mem_filter.mp hi).2 ▸ h i e)
  rw [info,neg_neg,along p v (fun j => log (q j)),along p v (fun j => log (marginal p v j))]
  exact (hp.push v).compare q hq hs h'

theorem Prob.capacity [Nonempty E] (hp : Prob p) (v : E → G) :
    info p v ≤ log (count v) := by
  let s := univ.image v
  have hc : #s = count v := by
    unfold s count
    rw [← Set.toFinset_range, Set.toFinset_card]
  let q := fun j => if j ∈ s then (count v : ℝ)⁻¹ else 0
  have ht : (0 : ℝ) < count v := Nat.cast_pos.mpr (count_pos v)
  have hj : ∀ i, q (v i) = (count v : ℝ)⁻¹ :=
    fun i => ite_eq_left (mem_image_of_mem v (mem_univ i))
  have hn : ∀ j, 0 ≤ q j := by intro j; unfold q; split <;> positivity
  have hw : ∑ j, q j ≤ 1 := by
    unfold q
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,hc,mul_inv_cancel₀ ht.ne']
  have he := hp.cost v q hn hw (fun i _ => by rw [hj]; positivity)
  simp only [hj,log_inv,← sum_mul,hp.2,one_mul] at he
  exact neg_le_neg_iff.mp he

theorem Prob.card_bound [Nonempty E] (hp : Prob p) (v : E → G) :
    info p v ≤ log (size G) :=
  (hp.capacity v).trans (log_le_log (Nat.cast_pos.mpr (count_pos v))
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)))

omit [Fintype G] in

theorem exact_info (p : E → ℝ) (v : E → G) (hv : Function.Injective v) :
    info p v = valH p := by
  have ee : ∀ i, marginal p v (v i) = p i := by
    intro i
    have t : univ.filter (fun j => v j = v i) = {i} := by ext; simp [hv.eq_iff]
    rw [marginal,t,sum_singleton]
  simp only [info,valH,ee]

theorem flat [Nonempty E] :
    Prob (fun _ : E => (size E)⁻¹) ∧ valH (fun _ : E => (size E)⁻¹) = log (size E) := by
  have h := size_pos E
  refine ⟨⟨fun _ => by positivity,?_⟩,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ h.ne'
  · rw [valH,sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    change -(size E * (size E)⁻¹ * _) = _
    rw [mul_inv_cancel₀ h.ne',one_mul,log_inv,neg_neg]

end

def diff {E G : Type} [Fintype E] [AddCommGroup G] (p : E → ℝ) (x y : E → G) :=
  info p (fun i => x i - y i)

def charge {E G : Type} [Fintype E] [AddCommGroup G] (p : E → ℝ) (x y : E → G) :=
  2 * info p x + 2 * info p y + info p (fun i => x i + y i)

def gain {E G : Type} [Fintype E] [AddCommGroup G] (p : E → ℝ) (x y : E → G) :=
  diff p x y + 2 * valH p - charge p x y

def Shift (F : Type) [Field F] (m r : ℕ) : Prop :=
  ∀ (E G : Type) [Fintype E] [Nonempty E] [Fintype G] [AddCommGroup G] [Module F G]
    (p : E → ℝ) (x y : E → G), Prob p → (∀ i j, x i = x j → y i = y j → i = j) →
    (denom m r : ℝ) * gain p x y ≤ m * (log (size G) + valH p)

def Reduced (F : Type) [Field F] (m r : ℕ) : Prop :=
  ∀ (E G : Type) [Fintype E] [Nonempty E] [Fintype G] [AddCommGroup G] [Module F G]
    (p : E → ℝ) (x y : E → G), Prob p → (∀ i j, x i = x j → y i = y j → i = j) →
    (denom m r : ℝ) * gain p x y ≤ m * (4 * diff p x y - 2 * valH p)

variable {F : Type} [Field F] {m r : ℕ}

theorem Reduced.shift (h : Reduced F m r) : Shift F m r := by
  intro E G _ _ _ _ _ p x y hp hi
  refine (h E G p x y hp hi).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold diff
  linarith only [hp.card_bound (fun e => x e - y e),hp.entropy_le (fun e => x e - y e)]

theorem Shift.restricted (h : Shift F m r) : Restricted F m r := by
  intro E G _ _ _ _ _ x y hd
  obtain ⟨hp,he⟩ := flat (E := E)
  have hi : ∀ i j, x i = x j → y i = y j → i = j := by
    intro i j a b
    apply hd
    dsimp only
    rw [a,b]
  have ht := h E G _ x y hp hi
  rw [gain,diff,exact_info _ _ hd,he,charge,add_comm (log (size G))] at ht
  apply via_logs
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (denom m r))) ht
  linarith only [hp.capacity x,hp.capacity y,hp.capacity (fun i => x i + y i)]

end

end Spectrum

namespace Spectrum

open Finset Real

open scoped Classical

noncomputable section

def alpha (m r : ℕ) : ℝ := inside m r / (degree m r : ℝ)

def beta (m r : ℕ) : ℝ := denom m r / (inside m r : ℝ)

variable {m r : ℕ}

theorem degree_pos (h : 0 < denom m r) : 0 < degree m r := by
  unfold denom at h
  unfold degree
  omega

theorem inside_pos (h : 0 < denom m r) : 0 < inside m r := by
  unfold denom at h
  unfold inside
  omega

theorem alpha_pos (h : 0 < denom m r) : 0 < alpha m r :=
  div_pos (Nat.cast_pos.mpr (inside_pos h)) (Nat.cast_pos.mpr (degree_pos h))

theorem cast_alpha (h : 0 < denom m r) : alpha m r * (degree m r : ℝ) = inside m r :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr (degree_pos h)).ne'

theorem cast_beta (h : 0 < denom m r) : beta m r * (inside m r : ℝ) = denom m r :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr (inside_pos h)).ne'

theorem powers (h : 0 < denom m r) (x y c t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (ht : 0 ≤ t) :
    let b := ((x*y)^2*c)^(beta m r)
    (b/t * t^(alpha m r))^(degree m r) ≤
      (b/t)^(extra m r) * (x*y)^(arm m r) * c^(denom m r) := by
  intro b
  have hb : 0 ≤ b := rpow_nonneg (by positivity) _
  rcases ht.eq_or_lt with he|he
  · rw [← he,div_zero,zero_mul,zero_pow (degree_pos h).ne']
    positivity
  have r1 : (t^(alpha m r))^(degree m r) = t^(inside m r) := by
    rw [← rpow_mul_natCast ht,cast_alpha h,rpow_natCast]
  have r2 : b^(inside m r) = (x*y)^(arm m r) * c^(denom m r) := by
    unfold b
    rw [← rpow_mul_natCast (by positivity),cast_beta h,rpow_natCast,mul_pow,
      ← pow_mul,show 2*denom m r = arm m r by unfold denom arm; omega]
  have e : degree m r = extra m r + inside m r := by unfold degree extra inside; omega
  rw [mul_pow,r1,e,pow_add,mul_assoc,← mul_pow,div_mul_cancel₀ b he.ne',r2,mul_assoc]

variable {G : Type} [Fintype G] [AddCommGroup G]

def entry (m r : ℕ) (a b c : G → ℝ) (d t : G) : ℝ :=
  ((a (d+t) * b t)^2 * c (d+t+t))^(beta m r)

def Mixed (F : Type) [Field F] (m r : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] [AddCommGroup A] [Module F A] (a b c : A → ℝ),
    Prob a → Prob b → Prob c →
      ∑ d, (∑ t, entry m r a b c d t)^(alpha m r) ≤ 1

def quota (f : G → G → ℝ) (d t : G) := f d t / ∑ s, f d s

omit [AddCommGroup G] in

theorem quota_bound (f : G → G → ℝ) (d : G) : ∑ t, quota f d t ≤ 1 := by
  unfold quota
  rw [← sum_div]
  exact div_self_le_one _

omit [AddCommGroup G] in

theorem quota_value (f : G → G → ℝ) (e : ℝ) (he : e ≠ 0) (d : G) :
    (∑ t, quota f d t * (∑ s, f d s)^e) = (∑ s, f d s)^e := by
  unfold quota
  rw [← sum_mul,← sum_div]
  by_cases h : ∑ s, f d s = 0
  · rw [h,zero_rpow he,mul_zero]
  · rw [div_self h,one_mul]

omit [AddCommGroup G] in

theorem row_sum (f : G → G → ℝ) (d : G) :
    (∑ i ∈ cells (fun p : G × G => p.1) d, f i.1 i.2) = ∑ t, f d t := by
  unfold cells
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [← ite_sum_zero]
  exact Fintype.sum_ite_eq' d (fun j => ∑ s, f j s)

variable {F : Type} [Field F]

omit [Fintype G] in

theorem entry_nn {a b c : G → ℝ} (_ha : ∀ i, 0 ≤ a i)
    (_hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (d t : G) :
    0 ≤ entry m r a b c d t :=
  rpow_nonneg (mul_nonneg (sq_nonneg _) (hc _)) _

theorem Restricted.mixed [Fintype F] (h : Restricted F m r)
    (hd : 0 < denom m r) : Mixed F m r := by
  intro A _ _ _ a b c ha hb hc
  let f := entry m r a b c
  let v := fun d => ∑ t, f d t
  let x := fun i : A × A => i.1 + i.2
  let y := fun i : A × A => i.2
  let z := fun i : A × A => quota f i.1 i.2
  let w := fun i : A × A => z i * (v i.1)^(alpha m r)
  have hf : ∀ d t, 0 ≤ f d t := entry_nn ha.1 hb.1 hc.1
  have hv : ∀ d, 0 ≤ v d := fun d => sum_nonneg (fun t _ => hf d t)
  have hz : ∀ i, 0 ≤ z i := fun i => div_nonneg (hf _ _) (hv _)
  have hrow : ∀ d, (∑ i ∈ cells (fun i => x i - y i) d, z i) ≤ 1 := by
    intro d
    have eq : (fun i => x i - y i) = (fun i : A × A => i.1) :=
      funext fun i => add_sub_cancel_right _ _
    rw [eq]
    exact (row_sum (quota f) d).le.trans (quota_bound _ _)
  let Q : Test m r 1 x y w :=
    ⟨a,b,c,z,ha.1,hb.1,hc.1,hz,(fun i => mul_nonneg (hz i) (rpow_nonneg (hv _) _)),
      ha.2.le,hb.2.le,hc.2.le,hrow,fun i =>
        powers hd _ _ _ _ (ha.1 (x i)) (hb.1 (y i)) (hc.1 (x i + y i)) (hv i.1)⟩
  have hi : ∀ i j, x i = x j → y i = y j → i = j := by
    intro i j h e
    unfold x at h
    unfold y at e
    rw [e] at h
    exact Prod.ext (add_right_cancel h) e
  have htt := Q.envelope F h hd zero_lt_one hi
  rw [one_pow,Fintype.sum_prod_type] at htt
  have eq : ∀ d, (∑ t, w (d,t)) = (v d)^(alpha m r) :=
    quota_value f _ (alpha_pos hd).ne'
  simp only [eq] at htt
  exact htt

variable {E : Type} [Fintype E] {p : E → ℝ}

omit [AddCommGroup G] in

theorem substochastic (u : G → ℝ) (hu : Prob u) (f : G → G → ℝ)
    (hf : ∀ d t, 0 ≤ f d t) (d y : E → G) (hi : Function.Injective (fun i => (d i,y i))) :
    ∑ i, u (d i) * quota f (d i) (y i) ≤ 1 := by
  let g := fun j : G × G => u j.1 * quota f j.1 j.2
  have hg : ∀ j, 0 ≤ g j := fun j => mul_nonneg (hu.1 _)
    (div_nonneg (hf _ _) (sum_nonneg fun _ _ => hf _ _))
  calc
    _ = ∑ j ∈ univ.image (fun i => (d i,y i)), g j := by rw [sum_image hi.injOn]
    _ ≤ ∑ j, g j := sum_le_univ_sum_of_nonneg hg
    _ ≤ ∑ j, u j := by
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro j _
      dsimp only [g]
      rw [← mul_sum]
      exact mul_le_of_le_one_right (hu.1 _) (quota_bound _ _)
    _ = _ := hu.2

omit [AddCommGroup G] in

theorem factors (h : 0 < denom m r) (hp : Prob p) (d y : E → G)
    (hi : Function.Injective (fun i => (d i,y i)))
    (f : G → G → ℝ) (hf : ∀ u v, 0 ≤ f u v)
    (hpos : ∀ i, 0 < p i → 0 < f (d i) (y i))
    (hm : ∑ u, (∑ v, f u v)^(alpha m r) ≤ 1) :
    (degree m r : ℝ) * info p d +
      (inside m r : ℝ) * (valH p - info p d + ∑ i, p i * log (f (d i) (y i))) ≤ 0 := by
  let u := marginal p d
  let v := fun j => ∑ s, f j s
  have hu := hp.push d
  have hv : ∀ j, 0 ≤ v j := fun j => sum_nonneg fun _ _ => hf j _
  have hvp : ∀ i, 0 < p i → 0 < v (d i) := by
    intro i h
    exact (hpos i h).trans_le (single_le_sum (fun j _ => hf _ j) (mem_univ _))
  have hc := hp.cost d (fun j => (v j)^(alpha m r))
    (fun j => rpow_nonneg (hv j) _) hm (fun i h => rpow_pos_of_pos (hvp i h) _)
  have e₁ : (∑ i, p i * log ((v (d i))^(alpha m r))) =
      alpha m r * ∑ i, p i * log (v (d i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rcases (hp.1 i).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul,mul_zero]
    rw [log_rpow (hvp i e),mul_left_comm]
  rw [e₁] at hc
  have he := hp.compare (fun i => u (d i) * quota f (d i) (y i))
    (fun i => mul_nonneg (hu.1 _) (div_nonneg (hf _ _) (hv _)))
    (substochastic u hu f hf d y hi)
    (fun i e => mul_pos (e.trans_le (hp.atom d i)) (div_pos (hpos i e) (hvp i e)))
  have e₂ : (∑ i, p i * log (u (d i) * quota f (d i) (y i))) =
      -info p d + ∑ i, p i * log (f (d i) (y i)) - ∑ i, p i * log (v (d i)) := by
    rw [info,neg_neg,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases (hp.1 i).eq_or_lt with e|e
    · simp only [← e,zero_mul,add_zero,sub_zero]
    have hv' := hvp i e
    have hu' : 0 < u (d i) := e.trans_le (hp.atom d i)
    have hf' := hpos i e
    change p i * log (u (d i) * (f (d i) (y i) / v (d i))) = _
    rw [log_mul hu'.ne' (div_pos hf' hv').ne',log_div hf'.ne' hv'.ne']
    unfold u
    ring
  rw [e₂] at he
  have t := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (degree m r))
  have a : (degree m r : ℝ) * alpha m r = inside m r := by
    rw [mul_comm,cast_alpha h]
  rw [← mul_assoc,a] at t
  have t' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (inside m r))
  unfold valH
  linarith only [t,t']

theorem Mixed.reduced (mix : Mixed F m r) (hd : 0 < denom m r) : Reduced F m r := by
  intro A B _ _ _ _ _ p x y hp hi
  let d := fun i => x i - y i
  let s := fun i => x i + y i
  let a := marginal p x
  let b := marginal p y
  let c := marginal p s
  let f := entry m r a b c
  have inj : Function.Injective (fun i => (d i,y i)) := by
    intro i j h
    have t : y i = y j := congrArg Prod.snd h
    have e : x i - y i = x j - y j := congrArg Prod.fst h
    rw [t] at e
    exact hi i j (sub_left_injective e) t
  have ha := hp.push x
  have hb := hp.push y
  have hc := hp.push s
  have fv : ∀ i, f (d i) (y i) =
      ((a (x i)*b (y i))^2*c (s i))^(beta m r) := by
    intro i
    simp only [f,entry,d,s,sub_add_cancel]
  have hx : ∀ i, 0 < p i → 0 < a (x i) := fun i e => e.trans_le (hp.atom x i)
  have hy : ∀ i, 0 < p i → 0 < b (y i) := fun i e => e.trans_le (hp.atom y i)
  have hs : ∀ i, 0 < p i → 0 < c (s i) := fun i e => e.trans_le (hp.atom s i)
  have hpos : ∀ i, 0 < p i → 0 < f (d i) (y i) := by
    intro i e
    rw [fv]
    exact rpow_pos_of_pos (mul_pos (pow_pos (mul_pos (hx i e) (hy i e)) _) (hs i e)) _
  have key := factors hd hp d y inj f (entry_nn ha.1 hb.1 hc.1) hpos (mix B a b c ha hb hc)
  have avg : ∑ i, p i * log (f (d i) (y i)) = -(beta m r * charge p x y) := by
    unfold charge info
    simp only [mul_neg, ← neg_add, neg_neg]
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases (hp.1 i).eq_or_lt with e|e
    · simp [← e]
    rw [fv,log_rpow (mul_pos (pow_pos (mul_pos (hx i e) (hy i e)) _) (hs i e)),
      log_mul (pow_pos (mul_pos (hx i e) (hy i e)) _).ne' (hs i e).ne',log_pow,
      log_mul (hx i e).ne' (hy i e).ne']
    unfold a b c s
    push_cast
    ring
  rw [avg, mul_add (inside m r : ℝ),mul_neg, ← mul_assoc (inside m r : ℝ) (beta m r),
    mul_comm (inside m r : ℝ) (beta m r),cast_beta hd] at key
  unfold gain diff
  change (denom m r : ℝ) * (info p d + 2 * valH p - charge p x y) ≤
    m * (4 * info p d - 2 * valH p)
  unfold degree inside denom at *
  push_cast at key ⊢
  linarith only [key]

theorem cycle (F : Type) [Field F] [Fintype F] (m r : ℕ) (h : 0 < denom m r) :
    (Restricted F m r → Mixed F m r) ∧ (Mixed F m r → Reduced F m r) ∧
      (Reduced F m r → Shift F m r) ∧ (Shift F m r → Restricted F m r) :=
  ⟨fun t => t.mixed h,fun t => t.reduced h,fun t => t.shift,fun t => t.restricted⟩

end

end Spectrum

theorem Conjectures.InfoInequalities.IngletonMixedSums : (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F] (m r : ℕ), 0 < 4*m + 2*r →
      let n := 4*m + 2*r
      let D := 10*m + 6*r
      let B := 10*m + 4*r
      let P := fun (E : Type) [Fintype E] (p : E → ℝ) =>
        (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
      let C : Prop :=
        ∀ (E G : Type) [Fintype E] [Nonempty E] [Fintype G] [AddCommGroup G] [Module F G]
          (x y : E → G), Function.Injective (fun i => x i - y i) →
          (Fintype.card E)^(D+m) ≤ (Fintype.card G)^m *
            (Fintype.card (Set.range x) * Fintype.card (Set.range y))^(8*m+4*r) *
            (Fintype.card (Set.range (fun i => x i + y i)))^n
      let R : Prop :=
        ∀ (G : Type) [Fintype G] [AddCommGroup G] [Module F G] (a b c : G → ℝ),
          P G a → P G b → P G c →
          (∑ d : G, (∑ t : G, ((a (d+t) * b t)^2 * c (d+t+t)) ^
            ((n : ℝ) / B)) ^ ((B : ℝ) / D)) ≤ 1
      let S := fun (cost : ℝ → ℝ → ℝ → ℝ) =>
        ∀ (E G : Type) [Fintype E] [Nonempty E] [Fintype G] [AddCommGroup G] [Module F G]
          (p : E → ℝ) (x y : E → G), P E p → (∀ i j, x i = x j → y i = y j → i = j) →
          let J := -∑ i, p i * Real.log (p i)
          let H := fun v : E → G => -∑ i, p i *
            Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v i), p j)
          let L := H (fun i => x i - y i)
          (n : ℝ) * (L + 2*J - (2*H x + 2*H y + H (fun i => x i + y i))) ≤
            (m : ℝ) * cost (Real.log (Fintype.card G)) J L
      let U := S (fun g j _ => g + j)
      let T := S (fun _ j l => 4*l - 2*j)
      (C → R) ∧ (R → T) ∧ (T → U) ∧ (U → C)) := by
  intro F _ _ m r h
  exact Spectrum.cycle F m r h
