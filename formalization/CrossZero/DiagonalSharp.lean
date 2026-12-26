module

public import CrossZero.OneProjected
public import CrossZero.FixedSharp

@[expose] public section

/-! Diagonal selection for independent small prescribed triples. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed

lemma choose_height {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ j in atTop, P j n) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ j in atTop, P j (r j) := by
  classical
  refine ⟨fun j => Nat.findGreatest (P j) j,Filter.tendsto_atTop.mpr fun n => ?_,?_⟩
  · filter_upwards [h n,eventually_ge_atTop n] with j hj hn
    exact Nat.le_findGreatest hn hj
  filter_upwards [h 0] with j hj
  exact Nat.findGreatest_spec (Nat.zero_le _) hj

lemma choose_pair {P : ℕ → ℝ → ℝ → Prop} (h : ∀ᶠ j in atTop, ∃ b δ, P j b δ) :
    ∃ b δ : ℕ → ℝ, ∀ᶠ j in atTop, P j (b j) (δ j) := by
  classical
  have hh (j : ℕ) : ∃ b δ : ℝ, (∃ u v, P j u v) → P j b δ := by
    by_cases he : ∃ u v, P j u v
    · obtain ⟨u,v,hp⟩ := he
      exact ⟨u,v,fun _ => hp⟩
    exact ⟨0,0,fun hs => False.elim (he hs)⟩
  choose b δ hd using hh
  exact ⟨b,δ,h.mono hd⟩

def reaches (m : Space → ℕ) (x : Space) (ε b δ : ℝ) : Prop :=
  |b| < ε ∧ |δ| < ε ∧ Realizes (chosen x b δ).field H (m x) ε

theorem along {x : ℕ → Space} {m : Space → ℕ}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∃ b δ, reaches m (x j) ε b δ) :
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (chosen (x j) (b j) (δ j)).field H (m (x j)) ε := by
  let e : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  obtain ⟨r,hr,he⟩ := choose_height (P := fun j n => ∃ b δ, reaches m (x j) (e n) b δ)
    (fun n => h _ (by unfold e; positivity))
  obtain ⟨b,δ,hp⟩ := choose_pair he
  have ht : Tendsto (fun j => e (r j)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr
  have hu (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, reaches m (x j) ε (b j) (δ j) := by
    filter_upwards [hp,ht.eventually (gt_mem_nhds hε)] with j hj hj'
    exact ⟨hj.1.trans hj',hj.2.1.trans hj',hj.2.2.mono (le_of_lt hj')⟩
  refine ⟨b,δ,Metric.tendsto_nhds.mpr fun ε hε => ?_,
    Metric.tendsto_nhds.mpr fun ε hε => ?_,fun ε hε => (hu ε hε).mono fun _ hj => hj.2.2⟩
  · exact (hu ε hε).mono fun j hj => by rw [Real.dist_eq,sub_zero]; exact hj.1
  exact (hu ε hε).mono fun j hj => by rw [Real.dist_eq,sub_zero]; exact hj.2.1

lemma small_free {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0:Params), |p.b| < ε ∧ |p.δ| < ε := by
  have hb : Continuous (fun p : Params => |p.b|) := by unfold Params.b; fun_prop
  have hd : Continuous (fun p : Params => |p.δ|) := by unfold Params.δ; fun_prop
  exact (hb.continuousAt.eventually (gt_mem_nhds (by simpa [Params.b] using hε))).and
    (hd.continuousAt.eventually (gt_mem_nhds (by simpa [Params.δ] using hε)))

theorem local_reaches {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0:Space), ∃ b δ, reaches guaranteed x ε b δ := by
  obtain ⟨M,hM,hv⟩ := Params.realizes_of_simple hε
  filter_upwards [finite_shots hM ((small_free hε).and hv)] with x hx
  obtain ⟨b,δ,⟨⟨hb,hd⟩,hr⟩,hs,_⟩ := hx
  exact ⟨b,δ,hb,hd,hr _ hs⟩

theorem guaranteed_sequence {B k α : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hk : Tendsto k atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 0)) :
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (Y (B j) (k j) (α j) (b j) (δ j))
        H (guaranteed (B j,k j,α j)) ε :=
  along (x := fun j => (B j,k j,α j)) (m := guaranteed)
    fun _ hε => (hB.prodMk_nhds (hk.prodMk_nhds ha)).eventually (local_reaches hε)

lemma guaranteed_eq {B k α : ℝ} (h : bound B k α < 3)
    (ha : α ≠ 0 ∨ bound B k α = 1) :
    guaranteed (B,k,α) = bound B k α := by
  simp only [guaranteed,bound] at *
  split_ifs at * <;> first | rfl | grind

theorem sharp_sequence {B k α : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hk : Tendsto k atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, bound (B j) (k j) (α j) < 3 ∧
      (α j ≠ 0 ∨ bound (B j) (k j) (α j) = 1)) :
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (Y (B j) (k j) (α j) (b j) (δ j))
        H (bound (B j) (k j) (α j)) ε := by
  obtain ⟨b,δ,hb,hd,he⟩ := guaranteed_sequence hB hk ha
  refine ⟨b,δ,hb,hd,fun ε hε => ?_⟩
  filter_upwards [he ε hε,h] with j hj hj'
  rwa [← guaranteed_eq hj'.1 hj'.2]

end CrossZero.Mixed
