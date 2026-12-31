import Mathlib

namespace CF441

open Module Submodule

theorem makeFlag {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m : ℕ} (U W : Submodule K V) (hu : U ≤ W)
    (t : Fin m) (F : Fin m → Submodule K V) (hm : Monotone F) (hle : ∀ j, F j ≤ U)
    (y : V) (hy : y ∈ W) (hy' : y ∉ U) :
    let J (j : Fin m) := if t ≤ j then F j ⊔ span K {y} else F j
    Monotone J ∧ ∀ j, J j ≤ W ∧ J j ⊓ U = F j ∧
      finrank K (J j) = finrank K (F j) + (if t ≤ j then 1 else 0) := by
  intro J
  constructor
  · intro i j hij
    unfold J
    split_ifs with hi hj hj
    · exact sup_le_sup_right (hm hij) _
    · exact (hj (hi.trans hij)).elim
    · exact (hm hij).trans le_sup_left
    · exact hm hij
  · intro j
    unfold J
    split_ifs with ht
    · refine ⟨?_, ?_, ?_⟩
      · exact sup_le ((hle j).trans hu) ((span_singleton_le_iff_mem y W).mpr hy)
      · rw [sup_inf_assoc_of_le _ (hle j),
          (disjoint_span_singleton_of_notMem hy').symm.eq_bot, sup_bot_eq]
      · have hn : y ∉ F j := fun hh => hy' (hle j hh)
        rw [ite_eq_left ht, finrank_sup_span_singleton hn]
    · exact ⟨(hle j).trans hu, inf_eq_left.mpr (hle j), by rw [ite_eq_right ht, Nat.add_zero]⟩

theorem fiber {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m : ℕ} (U W : Submodule K V) (hu : U ≤ W)
    (hd : Module.finrank K W = Module.finrank K U + 1) (t : Fin m)
    (F : Fin m → Submodule K V) (hm : Monotone F) (hle : ∀ j, F j ≤ U) :
    Nat.card {G : Fin m → Submodule K V // Monotone G ∧ ∀ j,
      G j ≤ W ∧ G j ⊓ U = F j ∧ Module.finrank K (G j) = Module.finrank K (F j) +
        (if t ≤ j then 1 else 0)} = Fintype.card K ^ (Module.finrank K U - Module.finrank K (F t)) := by
  classical
  let S := {G : Fin m → Submodule K V // Monotone G ∧ ∀ j,
      G j ≤ W ∧ G j ⊓ U = F j ∧ finrank K (G j) = finrank K (F j) +
        (if t ≤ j then 1 else 0)}
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt (show U < W from
    lt_of_le_of_ne hu (fun he => by rw [he] at hd; omega))
  obtain ⟨B,hB⟩ := (F t).exists_isCompl
  let D := U ⊓ B
  have du : D ≤ U := inf_le_left
  have hd1 : F t ⊔ D = U := by
    unfold D
    rw [inf_comm, ← sup_inf_assoc_of_le _ (hle t), hB.sup_eq_top, top_inf_eq]
  have hd2 : F t ⊓ D = ⊥ := by
    unfold D
    rw [← inf_assoc, inf_eq_left.mpr (hle t), hB.inf_eq_bot]
  have hd3 := Submodule.finrank_sup_add_finrank_inf_eq (F t) D
  rw [hd1,hd2,finrank_bot,add_zero] at hd3
  have hd4 (G : S) : G.val t ⊓ D = ⊥ := by
    unfold D
    rw [← inf_assoc, (G.property.2 t).2.1, hB.inf_eq_bot]
  let Y (u : D) := x - u.val
  have hy (u : D) : Y u ∉ U := fun hh => hx' (by
    simpa [Y] using U.add_mem hh (du u.property))
  have jprop (u : D) := makeFlag U W hu t F hm hle (Y u) (W.sub_mem hx (hu (du u.property))) (hy u)
  let J (u : D) (j : Fin m) := if t ≤ j then F j ⊔ span K {Y u} else F j
  let T : D → S := fun u => ⟨J u, jprop u⟩
  have tmem (u : D) : Y u ∈ (T u).val t := by
    change Y u ∈ J u t
    rw [show J u t = F t ⊔ span K {Y u} by simp [J]]
    exact (le_sup_right : span K {Y u} ≤ F t ⊔ span K {Y u}) (mem_span_singleton_self _)
  have inj : Function.Injective T := by
    intro u v he
    have hv := tmem v
    rw [← he] at hv
    have hw : v.val - u.val ∈ (T u).val t ⊓ D := by
      refine ⟨?_, D.sub_mem v.property u.property⟩
      have := ((T u).val t).sub_mem (tmem u) hv
      rwa [show Y u - Y v = v.val - u.val by unfold Y; abel] at this
    rw [hd4, mem_bot] at hw
    exact Subtype.ext (sub_eq_zero.mp hw).symm
  have surj : Function.Surjective T := by
    intro G
    have sw : G.val t ⊔ D = W := by
      apply eq_of_le_of_finrank_le (sup_le (G.property.2 t).1 (du.trans hu))
      have hu' := finrank_sup_add_finrank_inf_eq (G.val t) D
      rw [hd4, finrank_bot, (G.property.2 t).2.2, ite_eq_left le_rfl] at hu'
      omega
    obtain ⟨y,hy',v,hv,he⟩ := Submodule.mem_sup.mp (show x ∈ G.val t ⊔ D by rwa [sw])
    let u : D := ⟨v,hv⟩
    have hyt : Y u ∈ G.val t := by
      change x - v ∈ G.val t
      rwa [← he, add_sub_cancel_right]
    refine ⟨u, Subtype.ext (funext fun j => ?_)⟩
    apply eq_of_le_of_finrank_eq
    · have le : F j ≤ G.val j := by rw [← (G.property.2 j).2.1]; exact inf_le_left
      change J u j ≤ G.val j
      unfold J
      split_ifs with ht
      · exact sup_le le ((span_singleton_le_iff_mem _ _).mpr (G.property.1 ht hyt))
      · exact le
    · exact ((T u).property.2 j).2.2.trans (G.property.2 j).2.2.symm
  change Nat.card S = _
  rw [← Nat.card_congr (Equiv.ofBijective T ⟨inj,surj⟩),
    Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
  congr 1
  omega

end CF441

namespace CF441
open Finset

theorem numeric {n m : ℕ} (b : Fin n → Fin m) :
    (∀ k : Fin n, ∀ j, Nat.card {i : Fin n // i.val < k.val+1 ∧ b i ≤ j} =
      Nat.card {i : Fin n // i.val < k.val ∧ b i ≤ j} + if b k ≤ j then 1 else 0) ∧
    (∑ k : Fin n, (k.val - Nat.card {i : Fin n // i.val < k.val ∧ b i ≤ b k})) =
      Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ b p.2 < b p.1} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · intro k j
    by_cases h : b k ≤ j
    · have eq : univ.filter (fun i : Fin n => i.val < k.val+1 ∧ b i ≤ j) =
          insert k (univ.filter (fun i : Fin n => i.val < k.val ∧ b i ≤ j)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hi : i = k
        · subst i; simp [h]
        · rw [or_iff_right hi]
          exact and_congr_left' (by omega)
      rw [eq, card_insert_of_notMem (by simp), ite_eq_left h]
    · have eq : univ.filter (fun i : Fin n => i.val < k.val+1 ∧ b i ≤ j) =
          univ.filter (fun i : Fin n => i.val < k.val ∧ b i ≤ j) := by
        ext i
        by_cases hi : i = k
        · subst i; simp [h]
        · simp only [mem_filter, mem_univ, true_and]
          exact and_congr_left' (by omega)
      rw [eq, ite_eq_right h, Nat.add_zero]
  · rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.card_filter]
    have hh := Finset.card_filter_add_card_filter_not (s := Iio k) (p := fun i => b i ≤ b k)
    have hh' : (univ.filter (fun i : Fin n => i.val < k.val ∧ b i ≤ b k)).card +
        (univ.filter (fun i : Fin n => i < k ∧ b k < b i)).card = k.val := by
      rw [Fin.card_Iio] at hh
      have eq : Iio k = univ.filter (fun i : Fin n => i < k) := by ext; simp
      rw [eq] at hh
      simpa only [Finset.filter_filter, not_le, show ∀ i : Fin n, i.val < k.val ↔ i < k from fun _ => Iff.rfl] using hh
    exact Nat.sub_eq_of_eq_add' hh'.symm

end CF441


namespace CF441
theorem dim (K : Type) [Field K] (n : ℕ) :
    let E := fun k : ℕ => Submodule.span K
      (Set.range fun i : {i : Fin n // i.val < k} => (Pi.single i.val (1 : K) : Fin n → K))
    Monotone E ∧ (∀ k ≤ n, Module.finrank K (E k) = k) ∧ ∀ k ≥ n, E k = ⊤ := by
  intro E
  have hm : Monotone E := by
    intro i j h
    apply Submodule.span_mono
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    exact ⟨⟨x,hx.trans_le h⟩,rfl⟩
  have hd (k : ℕ) (hk : k ≤ n) : Module.finrank K (E k) = k := by
    let f := fun i : {i : Fin n // i.val < k} => i.1
    have h := (Pi.basisFun K (Fin n)).linearIndependent.comp f Subtype.val_injective
    have h' : LinearIndependent K (fun i : {i : Fin n // i.val < k} =>
        (Pi.single i.val (1 : K) : Fin n → K)) := by simpa [Function.comp_def,f] using h
    unfold E
    rw [finrank_span_eq_card h']
    let e : {i : Fin n // i.val < k} ≃ Fin k :=
      ⟨fun i => ⟨i.1.val,i.2⟩,fun i => ⟨⟨i.val,i.isLt.trans_le hk⟩,i.isLt⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Fintype.card_congr e,Fintype.card_fin]
  refine ⟨hm,hd,?_⟩
  intro k hk
  have eq : E n = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [hd n le_rfl])
  exact top_unique (eq ▸ hm hk)
end CF441


namespace CF441

open Finset Module

variable {n m : ℕ} (K : Type) [Field K] [Fintype K]
  (b : Fin n → Fin m) (s : Finset (Fin n))
  (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]

abbrev Flags := {F : Fin m → Submodule K V // Monotone F ∧
  ∀ j, finrank K (F j) = (s.filter fun i => b i ≤ j).card}

lemma rank {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (L W : Submodule K V) (h : L ≤ W) :
    Module.finrank K (W.map L.mkQ) + Module.finrank K L = Module.finrank K W := by
  have hh := (L.mkQ.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq W, Submodule.map_comap_subtype,
    Submodule.ker_mkQ, inf_eq_right.mpr h] at hh
  exact hh

omit [Fintype K] in
lemma quotientFiber (i : Fin n) (hi : i ∉ s) (hmin : ∀ j ∈ s, b i ≤ b j)
    (v : V) (hv : v ≠ 0) :
    Nat.card {F : Flags K b (insert i s) V // v ∈ F.val (b i)} =
      Nat.card (Flags K b s (V ⧸ (K ∙ v))) := by
  classical
  let L := K ∙ v
  have hl : finrank K L = 1 := finrank_span_singleton hv
  have he (j : Fin m) (hj : b i ≤ j) :
      ((insert i s).filter fun t => b t ≤ j).card = (s.filter fun t => b t ≤ j).card + 1 := by
    simp [filter_insert, hj, hi]
  have h0 (j : Fin m) (hj : ¬ b i ≤ j) : (s.filter fun t => b t ≤ j) = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun t ht h => hj ((hmin t ht).trans h)
  have h00 (j : Fin m) (hj : ¬ b i ≤ j) :
      ((insert i s).filter fun t => b t ≤ j) = ∅ := by rw [filter_insert, ite_eq_right hj, h0 j hj]
  let T := {F : Flags K b (insert i s) V // v ∈ F.val (b i)}
  have sub (F : T) (j : Fin m) (hj : b i ≤ j) : L ≤ F.val.val j :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (F.val.property.1 hj F.property)
  have bot (F : T) (j : Fin m) (hj : ¬ b i ≤ j) : F.val.val j = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [F.val.property.2 j, h00 j hj, card_empty])
  let f : T → Flags K b s (V ⧸ L) := fun F => ⟨fun j => (F.val.val j).map L.mkQ,
    fun _ _ h => Submodule.map_mono (F.val.property.1 h), by
      intro j
      by_cases hj : b i ≤ j
      · have hh := rank L _ (sub F j hj)
        rw [hl, F.val.property.2 j, he j hj] at hh
        exact Nat.add_right_cancel hh
      · rw [h0 j hj, card_empty]
        exact Submodule.finrank_eq_zero.mpr (by simp [bot F j hj])⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro F G h
    apply Subtype.ext
    apply Subtype.ext
    funext j
    by_cases hj : b i ≤ j
    · have heq : (F.val.val j).map L.mkQ = (G.val.val j).map L.mkQ :=
        congrFun (congrArg Subtype.val h) j
      have heq' := congrArg (Submodule.comap L.mkQ) heq
      rwa [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
        sup_eq_left.mpr (sub F j hj), sup_eq_left.mpr (sub G j hj)] at heq'
    · exact (bot F j hj).trans (bot G j hj).symm
  · intro G
    let H (j : Fin m) := if b i ≤ j then (G.val j).comap L.mkQ else ⊥
    have hL (j : Fin m) (hj : b i ≤ j) : L ≤ H j := by
      rw [show H j = _ from ite_eq_left hj]
      exact (L.comapMkQRelIso (G.val j)).property
    have hg (j : Fin m) : (H j).map L.mkQ = G.val j := by
      unfold H
      split_ifs with hj
      · exact Submodule.map_comap_eq_of_surjective L.mkQ_surjective _
      · rw [Submodule.map_bot]
        exact (Submodule.finrank_eq_zero.mp (by rw [G.property.2 j, h0 j hj, card_empty])).symm
    have hm : Monotone H := by
      intro j k hjk
      unfold H
      by_cases hj : b i ≤ j
      · rw [ite_eq_left hj, ite_eq_left (hj.trans hjk)]
        exact Submodule.comap_mono (G.property.1 hjk)
      · rw [ite_eq_right hj]
        exact bot_le
    have hh (j : Fin m) : finrank K (H j) = ((insert i s).filter fun t => b t ≤ j).card := by
      by_cases hj : b i ≤ j
      · rw [← rank L (H j) (hL j hj), hg, hl, G.property.2 j, he j hj]
      · simp [H,hj,h00 j hj]
    exact ⟨⟨⟨H, hm, hh⟩, (Submodule.span_singleton_le_iff_mem _ _).mp (hL _ le_rfl)⟩,
      Subtype.ext (funext hg)⟩

lemma countNZ (h : finrank K V = n) :
    Nat.card {v : V // v ≠ 0} = Fintype.card K ^ n - 1 := by
  classical
  have : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : V => x = 0),
    Module.card_eq_pow_finrank (K := K), h]
  simp

lemma countSub (W : Submodule K V) :
    Nat.card {v : {x : V // x ≠ 0} // v.val ∈ W} = Fintype.card K ^ finrank K W - 1 := by
  rw [← countNZ K W rfl]
  apply Nat.card_congr
  exact { toFun := fun v => ⟨⟨v.val.val, v.property⟩, fun h =>
            v.val.property (congrArg Subtype.val h)⟩
          invFun := fun v => ⟨⟨v.val.val, fun h => v.property (Subtype.ext h)⟩,v.val.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

lemma countSwap {A B : Type} [Fintype A] [Fintype B] (p : A → B → Prop) :
    (∑ a, Nat.card {y // p a y}) = ∑ b, Nat.card {x // p x b} := by
  rw [← Nat.card_sigma, ← Nat.card_sigma]
  apply Nat.card_congr
  exact { toFun := fun z => ⟨z.2.val, z.1, z.2.property⟩
          invFun := fun z => ⟨z.2.val, z.1, z.2.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

def fac (q d : ℕ) := ∏ i ∈ range d, ∑ h ∈ range (i+1), q^h

def prodFac (q : ℕ) := ∏ j : Fin m, fac q (s.filter fun t => b t = j).card

lemma inc (i : Fin n) (hi : i ∉ s) (q : ℕ) :
    prodFac b (insert i s) q =
      prodFac b s q * (∑ h ∈ range ((s.filter fun t => b t = b i).card+1), q^h) := by
  unfold prodFac
  rw [← prod_erase_mul _ _ (mem_univ (b i)), ← prod_erase_mul _ (fun j => fac q
    (s.filter fun t => b t = j).card) (mem_univ (b i)), mul_assoc]
  congr 1
  · refine prod_congr rfl ?_
    intro j hj
    simp [filter_insert, (mem_erase.mp hj).1.symm]
  · simp [filter_insert,hi,fac, prod_range_succ]

lemma step (i : Fin n) (hi : i ∉ s) (hmin : ∀ j ∈ s, b i ≤ b j)
    (hd : finrank K V = s.card + 1)
    (ih : ∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      finrank K W = s.card → Nat.card (Flags K b s W) * prodFac b s (Fintype.card K) =
        fac (Fintype.card K) s.card) :
    Nat.card (Flags K b (insert i s) V) * prodFac b (insert i s) (Fintype.card K) =
      fac (Fintype.card K) (s.card+1) := by
  classical
  have : Finite V := Module.finite_of_finite K
  let T := Flags K b (insert i s) V
  let Z := {v : V // v ≠ 0}
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite Z
  let q := Fintype.card K
  let d := (s.filter fun t => b t = b i).card
  have hd' (F : T) : finrank K (F.val (b i)) = d + 1 := by
    have he : (s.filter fun t => b t ≤ b i) = (s.filter fun t => b t = b i) := by
      refine filter_congr fun t ht => ⟨fun h => le_antisymm h (hmin t ht), fun h => h.le⟩
    rw [F.property.2, filter_insert, ite_eq_left le_rfl, he, card_insert_of_notMem]
    simp [hi]
  have hswap : Nat.card T * (q^(d+1) - 1) * prodFac b s q =
      (q^(s.card+1)-1) * fac q s.card := by
    have hb := countSwap (fun F : T => fun v : Z => v.val ∈ F.val (b i))
    have hl (F : T) : Nat.card {v : Z // v.val ∈ F.val (b i)} = q^(d+1)-1 := by
      rw [countSub K V, hd' F]
    simp only [hl,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at hb
    rw [hb, sum_mul]
    have hr (v : Z) : Nat.card {F : T // v.val ∈ F.val (b i)} * prodFac b s q =
        fac q s.card := by
      rw [quotientFiber K b s V i hi hmin v.val v.property]
      apply ih
      have he := (K ∙ v.val).finrank_quotient_add_finrank
      rw [finrank_span_singleton v.property, hd] at he
      exact Nat.add_right_cancel he
    simp only [hr, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [countNZ K V hd]
  have hq : 1 < q := Fintype.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega)
  rw [inc b s i hi]
  change Nat.card T * (prodFac b s q * (∑ h ∈ range (d+1), q^h)) * (q-1) =
    fac q (s.card+1) * (q-1)
  rw [show fac q (s.card+1) = fac q s.card * (∑ h ∈ range (s.card+1), q^h) from
    prod_range_succ (fun i => ∑ h ∈ range (i+1), q^h) _]
  rw [mul_assoc, mul_assoc (prodFac b s q), geom_sum_mul_of_one_le hq.le,
    mul_assoc (fac q s.card), geom_sum_mul_of_one_le hq.le, mul_comm (fac q s.card),
    ← hswap]
  ac_rfl

lemma count (hd : finrank K V = s.card) :
    Nat.card (Flags K b s V) * prodFac b s (Fintype.card K) = fac (Fintype.card K) s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing V with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · subst s
      have hc : Nat.card (Flags K b ∅ V) = 1 := by
        apply Nat.card_eq_one_iff_exists.mpr
        refine ⟨⟨fun _ => ⊥, monotone_const, by simp⟩, fun y => Subtype.ext ?_⟩
        funext j
        exact Submodule.finrank_eq_zero.mp (by rw [y.property.2 j]; simp)
      simp [hc,prodFac,fac]
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image b he
    have hrec := ih (s.erase i) (erase_ssubset hi)
    have hh : finrank K V = (s.erase i).card+1 :=
      hd.trans (card_erase_add_one hi).symm
    have hstep := step K b (s.erase i) V i (notMem_erase _ _)
      (fun j hj => hmin j (mem_of_mem_erase hj)) hh hrec
    rwa [insert_erase hi, card_erase_add_one hi] at hstep

theorem all (K : Type) [Field K] [Fintype K] (n m : ℕ) (b : Fin n → Fin m) :
  let V := Fin n → K
  let q := Fintype.card K
  let E := fun k : ℕ => Submodule.span K
    (Set.range fun i : {i : Fin n // i.val < k} => (Pi.single i.val (1 : K) : V))
  let flags := fun F : Fin m → Submodule K V =>
    Monotone F ∧ ∀ j, Module.finrank K (F j) = Nat.card {i // b i ≤ j}
  let cell := fun F : Fin m → Submodule K V =>
    flags F ∧ ∀ j k, Module.finrank K ↥(F j ⊓ E k) =
      Nat.card {i : Fin n // i.val < k ∧ b i ≤ j}
  let inv := Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ b p.2 < b p.1}
  let fac := fun d : ℕ => ∏ i ∈ Finset.range d, ∑ h ∈ Finset.range (i+1), q ^ h
  Nat.card {F // flags F} * (∏ j, fac (Nat.card {i // b i = j})) = fac n := by
  classical
  intro V q E flags cell inv fac
  have h := count K b univ V (by simp [V])
  simp only [Flags, prodFac, card_univ, Fintype.card_fin] at h
  simpa only [flags, Nat.card_eq_fintype_card, Fintype.card_subtype, fac, q, CF441.fac] using h

end CF441



theorem Conjectures.Liuxiv.V1PartialFlagCellCardinality : (∀ (K : Type) [Field K] [Fintype K] (n m : ℕ) (b : Fin n → Fin m),
  let V := Fin n → K
  let q := Fintype.card K
  let E := fun k : ℕ => Submodule.span K
    (Set.range fun i : {i : Fin n // i.val < k} => (Pi.single i.val (1 : K) : V))
  let flags := fun F : Fin m → Submodule K V =>
    Monotone F ∧ ∀ j, Module.finrank K (F j) = Nat.card {i // b i ≤ j}
  let cell := fun F : Fin m → Submodule K V =>
    flags F ∧ ∀ j k, Module.finrank K ↥(F j ⊓ E k) =
      Nat.card {i : Fin n // i.val < k ∧ b i ≤ j}
  let inv := Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ b p.2 < b p.1}
  let fac := fun d : ℕ => ∏ i ∈ Finset.range d, ∑ h ∈ Finset.range (i+1), q ^ h
  Nat.card {F // cell F} = q ^ inv ∧
    Nat.card {F // flags F} * (∏ j, fac (Nat.card {i // b i = j})) = fac n) := by
  classical
  intro K hK hfin n m b V q E flags cell inv fac
  have dim := CF441.dim K n
  have he : Monotone E := dim.1
  have he' : ∀ k ≤ n, Module.finrank K (E k) = k := dim.2.1
  have he'' : ∀ k ≥ n, E k = ⊤ := dim.2.2
  let _ : Finite V := Module.finite_of_finite K
  let _ : Finite (Submodule K V) := Finite.of_injective (fun U : Submodule K V => (U : Set V)) SetLike.coe_injective
  let R (k : ℕ) (j : Fin m) := Nat.card {i : Fin n // i.val < k ∧ b i ≤ j}
  let C (k : ℕ) (F : Fin m → Submodule K V) := Monotone F ∧
    ∀ j, F j ≤ E k ∧ ∀ l ≤ k, Module.finrank K ↥(F j ⊓ E l) = R l j
  have rank (k : ℕ) (F : Fin m → Submodule K V) (h : C k F) (j : Fin m) :
      Module.finrank K (F j) = R k j := by
    have hg := (h.2 j).2 k le_rfl
    rw [inf_eq_left.mpr (h.2 j).1] at hg
    exact hg
  have hc : C n = cell := by
    funext F
    apply propext
    have rt (k : ℕ) (hk : n ≤ k) (j : Fin m) : R k j = Nat.card {i // b i ≤ j} := by
      unfold R
      simp only [show ∀ i : Fin n, i.val < k from fun i => i.isLt.trans_le hk, true_and]
    constructor
    · intro h
      refine ⟨⟨h.1,fun j => (rank n F h j).trans (rt n le_rfl j)⟩,?_⟩
      intro j k
      rcases le_total k n with hkn|hnk
      · exact (h.2 j).2 k hkn
      · change Module.finrank K ↥(F j ⊓ E k) = R k j
        rw [he'' k hnk,inf_top_eq,rank n F h,rt n le_rfl,rt k hnk]
    · intro h
      exact ⟨h.1.1,fun j => ⟨by rw [he'' n le_rfl];exact le_top,fun k _ => h.2 j k⟩⟩
  have hstep (k : Fin n) : Nat.card {F // C (k.val+1) F} =
      Nat.card {F // C k.val F} * q ^ (k.val - R k.val (b k)) := by
    let f : {G // C (k.val+1) G} → {F // C k.val F} := fun G =>
      ⟨fun j => G.val j ⊓ E k.val, by
        refine ⟨fun i j h => inf_le_inf_right _ (G.property.1 h),fun j => ⟨inf_le_right,?_⟩⟩
        intro l hl
        rw [inf_assoc,inf_eq_right.mpr (he hl)]
        exact (G.property.2 j).2 l (by omega)⟩
    let _ := Fintype.ofFinite {F // C k.val F}
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
    suffices h : ∀ F, Nat.card {G // f G = F} = q^(k.val - R k.val (b k)) by
      simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
    intro F
    have z := CF441.fiber (E k.val) (E (k.val+1)) (he (Nat.le_succ _))
      (by rw [he' _ k.isLt,he' _ k.isLt.le]) (b k) F.val F.property.1 (fun j => (F.property.2 j).1)
    rw [he' _ k.isLt.le,rank _ _ F.property] at z
    apply Eq.trans _ z
    apply Nat.card_congr
    refine Equiv.ofBijective (fun G => ⟨G.val.val,G.val.property.1,?_⟩) ?_
    · intro j
      refine ⟨(G.val.property.2 j).1,congrArg (fun x => x.val j) G.property,?_⟩
      rw [rank _ _ G.val.property,rank _ _ F.property]
      exact (CF441.numeric b).1 k j
    · constructor
      · intro x y h
        have hxy := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext hxy)
      · intro G
        have hh (j : Fin m) := G.property.2 j
        have hG : C (k.val+1) G.val := by
          refine ⟨G.property.1,fun j => ⟨(hh j).1,?_⟩⟩
          intro l hl
          rcases Nat.eq_or_lt_of_le hl with rfl|h
          · rw [inf_eq_left.mpr (hh j).1,(hh j).2.2,rank _ _ F.property]
            exact ((CF441.numeric b).1 k j).symm
          have hle : l ≤ k.val := by omega
          rw [← inf_eq_right.mpr (he hle),← inf_assoc,(hh j).2.1]
          exact (F.property.2 j).2 _ hle
        exact ⟨⟨⟨G.val,hG⟩,Subtype.ext (funext fun j => (hh j).2.1)⟩,rfl⟩
  let a (k : ℕ) := if h : k < n then k - R k (b ⟨k,h⟩) else 0
  have hi (k : ℕ) (h : k ≤ n) : Nat.card {F // C k F} = q ^ ∑ i ∈ Finset.range k, a i := by
    induction k with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty,pow_zero,Nat.card_eq_one_iff_unique]
      have h0 : E 0 = ⊥ := Submodule.finrank_eq_zero.mp (he' _ h)
      constructor
      · have e (x : {F // C 0 F}) (j : Fin m) : x.val j = ⊥ :=
          bot_unique ((x.property.2 j).1.trans_eq h0)
        exact ⟨fun x y => Subtype.ext (funext fun j => (e x j).trans (e y j).symm)⟩
      · refine ⟨⟨fun _ => ⊥,monotone_const,fun j => ⟨bot_le,?_⟩⟩⟩
        intro l hl
        have : l = 0 := by omega
        simp [this,R]
    | succ k ih =>
      have hk : k < n := h
      rw [hstep ⟨k,hk⟩,ih hk.le,Finset.sum_range_succ,pow_add]
      simp only [a,dite_eq_left hk]
  constructor
  · rw [← hc,hi n le_rfl,← Fin.sum_univ_eq_sum_range]
    congr 1
    exact (Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)).trans (CF441.numeric b).2
  · exact CF441.all K n m b

