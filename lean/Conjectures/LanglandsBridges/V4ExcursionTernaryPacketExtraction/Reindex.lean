import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction.Poly
namespace ETP
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {n d : ℕ} {L : Subgroup (Mat k n)ˣ}
    {W : Subgroup Γ} {τ : Γ →* Equiv.Perm (Fin n)} {δ : Γ →* MulAut L}
    {S : ∀ m, (Fin m → Γ) → ((Fin m → L) → k) → Mat k d}

variable {m r : ℕ}

theorem large {y : Fin m → Γ} (hy : small n W y) :
    m+1 ≤ n^2+3 ∧ ∀ i, base 1 y i ∈ W := by
  refine ⟨Nat.succ_le_succ hy.1, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact W.one_mem
  | succ j => simpa using hy.2 j

theorem ceiling {y : Fin m → Γ} (hy : m ≤ n^2+3 ∧ ∀ i, y i ∈ W) :
    ok n W y := ⟨by have := hy.1; omega,hy.2⟩

theorem valid {y : Fin m → Γ} (hy : ∀ i, y i ∈ W) (hm : m + 1 ≤ 2*(n^2+3)) :
    ok n W (base 1 y) := by
  refine ⟨hm, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact W.one_mem
  | succ j => simpa using hy j

theorem remap (H : Rules W τ δ S) {y : Fin m → Γ} {z : Fin r → Γ}
    {g : (Fin r → L) → k} {s : Fin r → Fin m} (hy : ok n W y) (hz : ok n W z)
    (h : y ∘ s = z) (hg : bi δ z g) : S m y (fun x => g (x ∘ s)) = S r z g := by
  subst z
  exact H.remap _ _ hy _ s hz g hg

theorem reindex (H : Rules W τ δ S) {y : Fin m → Γ} (s : Fin r → Fin m)
    (hy : ok n W (base 1 y)) (hz : ok n W (base 1 (y ∘ s)))
    {f : (Fin r → L) → k} (hf : reg τ (y ∘ s) f) :
    single δ S y (fun u => f (u ∘ s)) = single δ S (y ∘ s) f := by
  let q := base (0 : Fin (m+1)) (fun i => (s i).succ)
  have eq : (base 1 y) ∘ q = base 1 (y ∘ s) := by
    funext i
    cases i using Fin.cases <;> simp [q]
  unfold single
  rw [← remap H hy hz eq (liftBi H hf)]
  apply congrArg (S _ _)
  funext x
  simp [liftF, q, Function.comp_def]

end
end ETP
