/-
  AuditAxioms.lean
  Independent axiom audit for all 38 substantive theorems in RIPUOmegaZero.
  Confirms every endpoint uses strictly standard Lean axioms within
  [propext, Classical.choice, Quot.sound] with 0 sorry, 0 native_decide.
-/
import RIPUOmegaZero

open RIPUOmegaZero

-- Core exact rational, Boltzmann cancellation, sech ratio, & complex matrix lemmas (6)
#print axioms RatQ.interval_diff_bound
#print axioms RatQ.boltzmann_commutator_cancellation
#print axioms RatQ.boltzmann_prefactor_le_four
#print axioms RatQ.boltzmann_prefactor_strict_lt_four
#print axioms RatQ.sech_ratio_eq_one_iff
#print axioms mTrace_mul_comm

-- KMS inner product, positivity, faithfulness, & adjoint symmetry (5)
#print axioms kmsInner_eq_doubleSum
#print axioms kmsNormSq_nonneg
#print axioms kmsNormSq_eq_zero_iff
#print axioms kmsNormSq_dag
#print axioms kmsNormSq_comm_dag_of_herm

-- Section 2: Energy pinching, Bohr-sector invariance, Δ_H-MONO covariance, & Δ_X refutation (6)
#print axioms energyPinch_idempotent
#print axioms energyPinch_self_adjoint
#print axioms davies_bohr_sector_invariant
#print axioms davies_commutes_energyPinch
#print axioms qubit_deltaX_noncommute_witness
#print axioms qubit_deltaX_coherence_creation_witness

-- Section 3: Fourier-envelope inheritance, Lorentzian saturation, & CORR falsifier (3)
#print axioms discrete_fourier_envelope_bound
#print axioms lorentzian_zero_freq_saturation
#print axioms stretching_memory_corr_falsifier

-- Section 4: Dual RIP-U upper envelopes & exact qutrit directionality separation (5)
#print axioms bridge_global_factor_two_improvement
#print axioms linearized_ripu_temperature_uniform_bound
#print axioms qutrit_directionality_exact_ratio
#print axioms qutrit_directionality_eta_1_32_lt_1e3
#print axioms qutrit_dark_subspace_kappa_down_zero

-- Section 5: Multi-channel ω = 0 identity, non-Hermitian refutation, KMS pairing, & sech law (9)
#print axioms omega0_commutes_with_s
#print axioms omega0_single_channel_dirichlet_identity
#print axioms kms_omega0_matrix_real_symmetric
#print axioms omega0_multichannel_dirichlet_identity
#print axioms omega0_nonhermitian_refutes_v1_appendixA
#print axioms omega0_complex_nonkms_gamma_breaks_stationarity
#print axioms omega0_paired_kms_nonhermitian_identity
#print axioms bohr_pair_exact_sech_law
#print axioms bohr_pair_sech_rational_witnesses

-- Section 6: Commutant kernel, spectral diagonalization, witness floor C1, & nonlinear bounds (4)
#print axioms omega0_kernel_iff_commutant
#print axioms omega0_diagonal_spectral_formula
#print axioms omega0_uniform_floor_and_witness_C1
#print axioms nonlinear_two_level_block_and_taylor_convexity
