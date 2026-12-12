-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.CliquePolynomial.TeimooriFaalFlatCliqueRoots

open Polynomial
open D5.S3.Combinatorics.Graph.CliquePolynomial.TeimooriFaalFlatCliqueRoots

-- The witness and its verification come from the fixed team refutation.
private abbrev block (i : Fin 4) : Finset (Fin 12) :=
  match i.val with
  | 0 => {0, 1, 4, 5}
  | 1 => {1, 2, 6, 7}
  | 2 => {2, 3, 8, 9}
  | _ => {3, 0, 10, 11}

private abbrev r4Adj (u v : Fin 12) : Prop :=
  ∃ i : Fin 4, u ∈ block i ∧ v ∈ block i ∧ u ≠ v

private def R4 : SimpleGraph (Fin 12) where
  Adj := r4Adj
  symm := ⟨by
    intro u v h
    rcases h with ⟨i, hu, hv, hne⟩
    exact ⟨i, hv, hu, hne.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨i, hu, _, hne⟩
    exact hne rfl⟩

private instance r4DecidableRel : DecidableRel R4.Adj := inferInstanceAs (DecidableRel r4Adj)

private lemma r4_flat : IsFlat R4 := by
  unfold IsFlat
  decide +kernel

-- An edge in a five-vertex clique would have three common neighbors.
private lemma r4_cliqueFree : R4.CliqueFree 5 := by
  intro s hs
  obtain ⟨hClique, hCard⟩ := hs
  obtain ⟨u, hu⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have hEraseU : (s.erase u).card = 4 := by
    rw [Finset.card_erase_of_mem hu, hCard]
  obtain ⟨v, hvErase⟩ : (s.erase u).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hvu, hv⟩ := Finset.mem_erase.mp hvErase
  have huv : R4.Adj u v := hClique hu hv hvu.symm
  have hEraseV : ((s.erase u).erase v).card = 3 := by
    rw [Finset.card_erase_of_mem hvErase, hEraseU]
  have hSubset : (s.erase u).erase v ⊆
      Finset.univ.filter (fun w => R4.Adj u w ∧ R4.Adj v w) := by
    intro w hw
    obtain ⟨hwv, hwErase⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwu, hws⟩ := Finset.mem_erase.mp hwErase
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, hClique hu hws hwu.symm, hClique hv hws hwv.symm⟩
  have hLower := Finset.card_le_card hSubset
  have hUpper := r4_flat u v huv
  omega

private abbrev cyc : List (Fin 12) := [4, 5, 0, 10, 11, 3, 8, 9, 2, 6, 7, 1]

private theorem hpath : ∀ v : Fin 12, (cyc.rotate (cyc.idxOf v + 1)).dropLast ≠ [] ∧
    ((cyc.rotate (cyc.idxOf v + 1)).dropLast).IsChain R4.Adj ∧
    v ∉ (cyc.rotate (cyc.idxOf v + 1)).dropLast ∧
    ∀ w, w ≠ v → w ∈ (cyc.rotate (cyc.idxOf v + 1)).dropLast := by
  simp only [cyc]
  decide +kernel

private theorem r4_biconnected :
    D5.S3.StatisticalMechanics.DimerVirialFourthDifferenceRefutation.Biconnected R4 := by
  have hconn : ∀ {W : Type} (H : SimpleGraph W) (l : List W) (hne : l ≠ []),
      l.IsChain H.Adj → (∀ x, x ∈ l) → H.Connected := by
    intro W H l hne hc hall
    classical
    refine (SimpleGraph.connected_iff_exists_forall_reachable H).mpr ⟨l.head hne, fun x => ?_⟩
    refine ⟨(SimpleGraph.Walk.ofSupport l hne hc).takeUntil x ?_⟩
    rw [SimpleGraph.Walk.support_ofSupport]
    exact hall x
  have hcyc : cyc ≠ [] ∧ cyc.IsChain R4.Adj := by decide +kernel
  refine ⟨hconn R4 cyc hcyc.1 hcyc.2 (by decide +kernel), fun v => ?_⟩
  obtain ⟨hne, hc, hv, hw⟩ := hpath v
  have hs : ∀ a ∈ (cyc.rotate (cyc.idxOf v + 1)).dropLast, a ∈ ({v}ᶜ : Set (Fin 12)) :=
    fun a ha hav => hv (Set.mem_singleton_iff.mp hav ▸ ha)
  refine hconn _ (((cyc.rotate (cyc.idxOf v + 1)).dropLast).pmap Subtype.mk hs)
    (by rw [Ne, List.pmap_eq_nil_iff]; exact hne)
    (List.isChain_pmap_of_isChain (S := (R4.induce {v}ᶜ).Adj) (f := Subtype.mk)
      (fun a b _ _ h => h) hc hs) ?_
  intro x
  exact List.mem_pmap.mpr ⟨x.1, hw x.1 x.2, rfl⟩

private lemma r4_c0 : (R4.cliqueFinset 0).card = 1 := by
  have h : R4.cliqueFinset 0 = {∅} := by
    ext s
    simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_zero,
      Finset.mem_singleton]
  rw [h, Finset.card_singleton]

private lemma r4_c1 : (R4.cliqueFinset 1).card = 12 := by
  calc
    (R4.cliqueFinset 1).card = (Finset.univ.image fun v : Fin 12 => ({v} : Finset (Fin 12))).card := by
      apply congrArg Finset.card
      ext s
      simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_one,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
    _ = 12 := by
      rw [Finset.card_image_of_injective _ Finset.singleton_injective]
      rfl

private lemma r4_c2 : (R4.cliqueFinset 2).card = 24 := by
  decide +kernel

private lemma r4_c3 : (R4.cliqueFinset 3).card = 16 := by
  decide +kernel

private lemma r4_c4 : (R4.cliqueFinset 4).card = 4 := by
  decide +kernel

private lemma r4_c5 : (R4.cliqueFinset 5).card = 0 := by
  rw [(SimpleGraph.CliqueFree.mono (by decide : 5 ≤ 5) r4_cliqueFree).cliqueFinset]
  rfl
private lemma r4_c6 : (R4.cliqueFinset 6).card = 0 := by
  rw [(SimpleGraph.CliqueFree.mono (by decide : 5 ≤ 6) r4_cliqueFree).cliqueFinset]
  rfl
private lemma r4_c7 : (R4.cliqueFinset 7).card = 0 := by
  rw [(SimpleGraph.CliqueFree.mono (by decide : 5 ≤ 7) r4_cliqueFree).cliqueFinset]
  rfl
private lemma r4_c8 : (R4.cliqueFinset 8).card = 0 := by
  rw [(SimpleGraph.CliqueFree.mono (by decide : 5 ≤ 8) r4_cliqueFree).cliqueFinset]
  rfl
private lemma r4_c9 : (R4.cliqueFinset 9).card = 0 := by
  rw [(SimpleGraph.CliqueFree.mono (by decide : 5 ≤ 9) r4_cliqueFree).cliqueFinset]
  rfl
private lemma r4_c10 : (R4.cliqueFinset 10).card = 0 := by
  rw [(SimpleGraph.CliqueFree.mono (by decide : 5 ≤ 10) r4_cliqueFree).cliqueFinset]
  rfl
private lemma r4_c11 : (R4.cliqueFinset 11).card = 0 := by
  rw [(SimpleGraph.CliqueFree.mono (by decide : 5 ≤ 11) r4_cliqueFree).cliqueFinset]
  rfl
private lemma r4_c12 : (R4.cliqueFinset 12).card = 0 := by
  rw [(SimpleGraph.CliqueFree.mono (by decide : 5 ≤ 12) r4_cliqueFree).cliqueFinset]
  rfl

private noncomputable def pZ : ℤ[X] := 4 * (1 + X)^4 - 4 * X - 3

private lemma cliquePoly_R4 : cliquePoly R4 = pZ := by
  classical
  norm_num [cliquePoly, Finset.sum_range_succ, r4_c0, r4_c1, r4_c2, r4_c3, r4_c4,
    r4_c5, r4_c6, r4_c7, r4_c8, r4_c9, r4_c10, r4_c11, r4_c12, pZ,
    Polynomial.C_ofNat, Polynomial.C_pow] ; ring

private noncomputable def p : ℝ[X] := C 1 + C 12 * X + C 24 * X^2 + C 16 * X^3 + C 4 * X^4

private lemma p_deriv : p.derivative = 16 * (1 + X)^3 - 4 := by
  simp [p, derivative_add, derivative_mul, derivative_pow]
  norm_num [Polynomial.C_ofNat] ; ring

private lemma p_deriv_deriv : p.derivative.derivative = 48 * (1 + X)^2 := by
  rw [p_deriv]
  simp [derivative_sub, derivative_mul, derivative_pow]
  norm_num [Polynomial.C_ofNat] ; ring

private lemma p_ne_zero : p ≠ 0 := by
  intro h
  have hc := congrArg (fun q : ℝ[X] => q.eval 0) h
  norm_num [p] at hc

private lemma p_deriv_ne_zero : p.derivative ≠ 0 := by
  intro h
  have hc := congrArg (fun q : ℝ[X] => q.eval 0) h
  norm_num [p_deriv] at hc

private lemma p_natDegree : p.natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have hdeg : p.degree ≤ (4 : WithBot ℕ) := by
      rw [degree_le_iff_coeff_zero]
      intro n hn
      have hn' : 4 < n := by exact_mod_cast hn
      have h0 : n ≠ 0 := Nat.ne_zero_of_lt hn'
      have h1' : 1 ≠ n := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      have h4 : n ≠ 4 := Ne.symm (Nat.ne_of_lt hn')
      simp [p, coeff_add, coeff_one, coeff_X, h0, h1', h2, h3, h4]
    exact natDegree_le_iff_degree_le.mpr hdeg
  · norm_num [p, coeff_add, coeff_one, coeff_C_mul_X_pow, coeff_C, coeff_X]

private lemma p_deriv_root_unique {x y : ℝ}
    (hx : p.derivative.IsRoot x) (hy : p.derivative.IsRoot y) : x = y := by
  have hx' : 4 * (x + 1)^3 = 1 := by
    rw [p_deriv, IsRoot] at hx
    norm_num at hx ⊢
    linarith
  have hy' : 4 * (y + 1)^3 = 1 := by
    rw [p_deriv, IsRoot] at hy
    norm_num at hy ⊢
    linarith
  have hc : (x + 1)^3 = (y + 1)^3 := by linarith
  have hinj : Function.Injective (fun t : ℝ => t ^ 3) := Odd.pow_injective (by decide)
  have hxy : x + 1 = y + 1 := hinj hc
  linarith

private lemma p_deriv_roots_nodup : p.derivative.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_contra h
  have hm : 1 < p.derivative.rootMultiplicity x := Nat.lt_of_not_le h
  have hr := (one_lt_rootMultiplicity_iff_isRoot p_deriv_ne_zero).mp hm
  have hrr := hr.2
  rw [p_deriv_deriv, IsRoot] at hrr
  have hx : x = -1 := by
    norm_num at hrr
    nlinarith [sq_nonneg (x + 1)]
  subst x
  have hr0 := hr.1
  rw [p_deriv, IsRoot] at hr0
  norm_num at hr0

private lemma p_deriv_roots_card_le_one : p.derivative.roots.card ≤ 1 := by
  rw [← Multiset.toFinset_card_of_nodup p_deriv_roots_nodup]
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply p_deriv_root_unique
  · exact (mem_roots p_deriv_ne_zero).mp (Multiset.mem_toFinset.mp hx)
  · exact (mem_roots p_deriv_ne_zero).mp (Multiset.mem_toFinset.mp hy)

private lemma p_not_splits : ¬ p.Splits := by
  intro hp
  have hc := Polynomial.card_roots_le_derivative p
  rw [← hp.natDegree_eq_card_roots, p_natDegree] at hc
  have hd := p_deriv_roots_card_le_one
  omega

private lemma p_has_nonreal_root : ¬ ∀ z : ℂ, aeval z (p.map (algebraMap ℝ ℂ)) = 0 → z.im = 0 := by
  intro hall
  apply p_not_splits
  apply Splits.of_splits_map (algebraMap ℝ ℂ)
  · exact IsAlgClosed.splits _
  · intro z hz
    have hz0 : aeval z (p.map (algebraMap ℝ ℂ)) = 0 := by
      exact (mem_roots (map_ne_zero p_ne_zero)).mp hz
    have him : z.im = 0 := hall z hz0
    refine ⟨z.re, ?_⟩
    apply Complex.ext <;> simp [him]

private lemma pZ_map_real : pZ.map (algebraMap ℤ ℝ) = p := by
  norm_num [pZ, p, Polynomial.C_mul, ← Polynomial.C_mul, Polynomial.C_ofNat,
    Polynomial.C_pow] ; ring

private lemma pZ_map_complex : pZ.map (algebraMap ℤ ℂ) = p.map (algebraMap ℝ ℂ) := by
  rw [← pZ_map_real, Polynomial.map_map]
  apply congrArg (fun f : ℤ →+* ℂ => pZ.map f)
  ext n
  simp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hall : ∀ z : ℂ, aeval z (cliquePoly R4) = 0 → z.im = 0 :=
    h (Fin 12) R4 (by decide) r4_biconnected r4_cliqueFree r4_flat
  apply p_has_nonreal_root
  intro z hz
  apply hall
  rw [cliquePoly_R4]
  calc
    aeval z pZ = eval₂ (algebraMap ℤ ℂ) z pZ := rfl
    _ = aeval z (p.map (algebraMap ℝ ℂ)) := by
      rw [aeval_def, ← pZ_map_complex]
      simp [eval₂_eq_eval_map, Algebra.algebraMap_self]
    _ = 0 := hz
