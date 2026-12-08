/-
  AuditAxioms.lean
  Exhaustive #print axioms audit for all headline theorems in GNSQuotientCore and GNSQuotientModels.
  Every theorem must depend strictly on standard axioms within [propext, Classical.choice, Quot.sound].
-/
import GNSQuotientCore
import GNSQuotientModels

open GNSQuotient
open GNSQuotient.HermitianPSD

-- Module 1: Abstract Hermitian PSD Forms & Certified Direct GNS Quotient
#print axioms hermitian_cauchy_schwarz
#print axioms isotropic_iff_radical
#print axioms radical_zero
#print axioms radical_add
#print axioms radical_neg
#print axioms radical_smul
#print axioms symm_op_preserves_radical
#print axioms gnsInner_conj_symm
#print axioms gnsInner_nonneg
#print axioms gnsInner_definite
#print axioms gnsLiftOp_self_adjoint

-- Module 2: Arbitrary-Depth Factorization, Potts Decomposition & 3-Regime Null Space
#print axioms reflPairing_eq_kernelForm
#print axioms reflPairingPsi_eq_kernelForm
#print axioms potts_partition_exact
#print axioms potts_partition_pos
#print axioms potts_kernelForm_self
#print axioms potts_orthogonal_decomp
#print axioms potts_reflection_positivity
#print axioms potts_null_iff_ker_phi
#print axioms potts_critical_zero_null_iff
#print axioms potts_critical_zero_strict_enlargement
#print axioms potts_antiferro_breakdown

-- Module 2: Constructive Right Inverse, Conditional-Expectation Split & Complete Null Basis
#print axioms phiMap_rightInvUnif
#print axioms condExpProj_idem_and_split
#print axioms phiMap_nullBasisElem
#print axioms reflPairing_nullBasisElem_all
#print axioms nullBasisElem_ne_zero
#print axioms ker_phi_basis_expansion
#print axioms nullBasis_linear_indep

-- Module 2: Depth Inclusion, Temporal Shift, Quotient Isometry & Transfer Contraction
#print axioms timeShift_depthEmbed_comm
#print axioms phiMap_timeShift
#print axioms timeShift_preserves_ker_phi
#print axioms perron_depthEmbed_intertwines
#print axioms perron_depthEmbed_preserves_ker
#print axioms phiMap_depthEmbed_potts
#print axioms normPairing_depth_invariant
#print axioms timeShift_symmetric_norm
#print axioms gnsQuot_bijective_by_phi
#print axioms gnsQuot_isometry_orthogonal
#print axioms gnsQuot_unitary_q2
#print axioms potts_transfer_eigenaction_and_contraction

-- Module 2: Perron-Consistency Dichotomy & 1+1D Axial-Gauge Equivalence
#print axioms open_depthEmbed_breaks_ker_witness
#print axioms perron_witness_5_2_2
#print axioms axial_gauge_plaquette_eq_spin_bond
