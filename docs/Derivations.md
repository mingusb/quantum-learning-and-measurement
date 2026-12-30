# Proof guide for v1

Brian Mingus  ·  Universal resource laws for quantum learning and measurement

The 77 entries for the article link to 360 passages in the supplement. The supplement includes 55 numbered results and 30 proof environments. A proof can span several headings.

The integrated audit covers 5,210 modules and 15,434 distinct declarations in 15,438 axiom reports. This guide selects 3,997 declarations from 1,819 modules. The offline HTML includes the exact types and the axiom reports. The source in each case is in `Quantum-Lean-5210.zip`.

**Lean** links a passage to formal results used in its argument. The link is a reading judgment. Lean checks the formal declarations under their displayed hypotheses. **Review** marks a specific additional check. **Model** states inputs or assumptions used in a calculation. **Computation** reports a result of a program. **Convention**, **Context** and **Guide** identify definitions and expository text.

Computation 7 · Context 1 · Convention 7 · Guide 32 · Lean 309 · Model 4

## Scope checks

No further specific issues are flagged in the current crosswalk.

## Article and Methods

| ID | Lines | Subject | Supplement |
|---|---|---|---|
| A01 | 16–16 | Abstract | D027 D028 D029 D031 D033 D034 D035 D061 D089 D092 D093 D098 D101 D126 D127 D128 D129 D130 D306 D307 D308 D309 D310 D311 D312 D313 D314 D118 D119 D120 D121 D134 D156 D157 D158 D159 D160 D161 |
| A02 | 19–19 | Two grains of dust | D099 D100 D101 D306 D307 D308 D309 D310 D311 D312 |
| A03 | 21–23 | Two laboratories and a numerical example | D001 D002 D003 D004 D005 D027 D029 D031 D115 D116 D117 D118 D119 D120 D121 D122 D123 D124 D125 D126 D127 D128 D129 D130 D131 |
| A04 | 27–27 | Admissible comparisons | D001 D002 D003 D004 D005 D027 D028 D029 D030 |
| A05 | 29–29 | One input for two unitaries | D033 D143 D144 D145 D146 D147 |
| A06 | 31–31 | Two conjectures and four rotations | D033 D034 D143 D144 D145 D146 D147 D148 D149 D150 D151 |
| A07 | 33–33 | A million devices | D035 D152 D153 D154 D155 D156 D157 D158 D159 D160 D161 |
| A08 | 35–37 | At most 100 errors with two calls per device | D034 D035 D152 D153 D154 D155 |
| A09 | 39–39 | How far can I get with a shared budget? | D035 D156 D157 D158 D161 |
| A10 | 41–41 | What do 10,000 extra calls buy? | D035 D159 D160 D161 |
| A11 | 43–53 | What one qubit keeps for one or several quantities | D006 D007 D008 D009 D010 D011 D012 D013 D014 D015 D016 D027 D028 D029 D030 D031 D109 D110 D111 D112 D113 D115 D116 D117 D118 D119 D120 D121 D122 D123 D124 D125 D126 D127 D128 D129 D130 D131 D132 D133 D134 D135 D136 |
| A12 | 55–55 | Repetition with feedback | D032 D137 D138 D139 D140 D141 D142 |
| A13 | 59–59 | Reading three phase channels with two orders | D036 D162 D163 D164 D165 D166 D167 D168 D353 |
| A14 | 61–61 | Full and optimized interrogation at 512 calls | D019 D020 D354 |
| A15 | 63–68 | Sharp fraction at every number of calls | D019 D020 D021 D022 D023 D024 D025 D026 |
| A16 | 73–73 | Figure 1. Interrogation strength | D019 D020 D021 D022 D023 D024 D025 D026 D354 |
| A17 | 78–84 | Three uses and one reset | D073 D074 D075 D208 D209 D210 D211 |
| A18 | 86–91 | Optimizing over duration laws | D073 D074 D208 D209 D210 D211 |
| A19 | 93–93 | Maximum duration and prescribed lengths | D075 D212 D213 D214 D215 D216 D217 D218 D219 D220 D221 |
| A20 | 95–95 | Binary choice under stopping | D076 D077 D222 D223 D224 D225 D226 D227 D228 D229 D230 D231 D232 D233 D234 D235 D236 D237 D238 D239 D240 D241 D355 |
| A21 | 100–100 | Figure 2. The two stopping criteria | D073 D074 D075 D076 D077 D208 D209 D210 D211 D230 D236 D237 D238 D239 D240 D241 D355 |
| A22 | 106–116 | A common fit for future decisions | D082 D083 D084 D085 D086 D087 D088 D259 D260 D261 D262 D263 D264 D265 D266 D267 |
| A23 | 118–123 | How dimension enters the calibration price | D078 D079 D080 D081 D246 D247 D248 D249 D250 D251 D252 D253 D254 D255 D256 D257 D258 |
| A24 | 127–133 | Keeping the qubit for three calls | D350 D351 |
| A25 | 137–137 | One quantity in the presence of nuisance parameters | D039 D057 D058 D059 D073 D176 D242 D243 D244 D245 |
| A26 | 139–139 | Substitution at a random position | D052 D053 D054 D055 D067 D068 D069 D070 D071 D193 D194 D195 D196 D197 D198 D199 D200 D201 D202 D203 |
| A27 | 141–141 | Rank, register size and timing | D061 D062 D063 D064 D065 D066 D194 D195 D196 D197 D198 D199 D200 D201 D202 |
| A28 | 146–146 | Figure 3. Placing eight large registers | D061 D062 D063 D064 D065 D066 D354 |
| A29 | 151–160 | Certification under a memory and lifetime constraint | D041 D042 D043 D044 D045 D046 D047 D048 D049 D050 D178 D179 D180 D181 D182 D183 D184 D185 D186 D187 D188 D189 D190 D191 D192 |
| A30 | 164–171 | Learning an interaction in continuous time | D089 D090 D268 D269 D270 D271 D272 D273 D274 D275 D276 D277 D278 D279 D280 |
| A31 | 173–173 | Escape of a spectral window | D091 D092 D282 D283 D284 |
| A32 | 175–180 | Price of learning a stationary Gaussian field | D093 D094 D095 D096 D097 D282 D283 D284 D285 D286 D287 D288 D289 D290 |
| A33 | 184–186 | Relative motion at all phases | D099 D307 D309 D310 |
| A34 | 188–188 | An optimal measurement for all losses | D101 D313 D314 |
| A35 | 190–192 | Unobserved phase and the detectable advantage | D103 D318 |
| A36 | 194–194 | Known and unknown signs on the ephemeris example | D101 D102 D311 D312 D315 D317 |
| A37 | 196–196 | The cost of losing the sign of the waveform | D112 D113 D313 D314 D315 D316 D317 |
| A38 | 198–198 | Effect of a bounded change to the template | D104 D320 D321 |
| A39 | 202–202 | Calibrated and uncalibrated slopes | D100 D101 D315 D325 D326 |
| A40 | 204–204 | Five durations with loss on the stored qubit | D105 D322 D323 D324 D325 D349 |
| A41 | 206–206 | Shared uncertainty and a change in attribution | D327 D328 D329 D330 D331 D332 |
| A42 | 208–208 | Optimal schedule under protected storage | D106 D346 D347 D348 D349 |
| A43 | 213–213 | Figure 4. Two locations of loss | D105 D106 D322 D323 D324 D325 D326 D346 D347 D348 D349 D353 |
| A44 | 217–217 | Changes in contact probability | D335 D336 |
| A45 | 219–219 | Breakup, horizon crossing and direction of capture | D337 D338 D339 D340 D341 D342 D343 D344 |
| A46 | 221–221 | Laboratory comparison of loss mechanisms | D105 D106 D322 D323 D324 D325 D346 D347 D348 D349 |
| A47 | 226–235 | Product normalization and the allowed sequences | D001 D002 D003 D004 D005 D027 D030 |
| A48 | 239–243 | Coherence multipliers and their realization | D006 D007 D008 D115 |
| A49 | 245–250 | The contrast program | D009 D010 D011 D012 D013 D027 D028 D029 D030 D031 D115 D116 D117 D118 D119 D120 D121 D122 D123 D124 D125 D126 D127 D128 D129 D130 D131 D132 D133 D134 D135 D136 |
| A50 | 252–256 | Setting the exposure after selecting the list | D027 D031 D117 D118 D119 D120 D121 D134 |
| A51 | 258–258 | Fisher information at zero probabilities | D004 D015 D016 D017 D018 D109 D110 D111 D112 D113 D114 |
| A52 | 262–269 | Stopping recursion and the filter | D073 D074 D075 D208 D209 D210 D211 |
| A53 | 271–271 | Angle recursion for two unitaries | D076 D077 D222 D223 D224 D225 D226 D227 D228 D229 D230 D231 D232 D233 D234 D235 |
| A54 | 275–283 | Optimal encoding with one protected coherence | D019 D020 D021 D022 D023 D024 D025 D026 |
| A55 | 287–287 | Gram matrices for a retained output | D052 D053 D054 D055 D067 D068 D069 D070 D071 D072 D199 D200 D201 D202 D203 D204 D205 D206 D207 |
| A56 | 289–289 | Recursion for registers of changing size | D061 D062 D063 D064 D065 D066 D193 D194 D195 D196 D197 D198 |
| A57 | 293–293 | Detecting an unknown line with bounded storage | D041 D046 D047 D048 D049 D050 D178 D179 D180 D181 D182 D183 D184 D185 D186 |
| A58 | 295–297 | Confidence, charges and expected cost | D043 D044 D045 D046 D047 D048 D049 D050 D187 D188 D189 D190 D191 D192 |
| A59 | 301–308 | Dimension and one future call | D078 D079 D080 D081 D246 D247 D248 D249 D250 D251 D252 D253 D254 D255 D256 D257 D258 |
| A60 | 310–310 | Future decisions and calibration | D082 D083 D084 D085 D086 D087 D088 D259 D260 D261 D262 D263 D264 D265 D266 D267 |
| A61 | 312–317 | Stopping on a segment and renewal | D084 D085 D086 D087 D088 D259 D260 D261 D262 D263 D264 D265 D266 D267 |
| A62 | 321–326 | Operational distance for a spin | D089 D090 D268 D269 D270 D271 D272 |
| A63 | 328–332 | Moment recovery and the sharp exponent | D089 D090 D268 D269 D270 D271 D272 D273 D274 D275 D276 D277 D278 D279 D280 |
| A64 | 334–334 | Gaussian assumptions and coupling | D091 D092 D281 D282 D283 D284 |
| A65 | 336–336 | Four modes, two batches and outcome errors | D093 D094 D095 D096 D097 D098 D282 D283 D284 D285 D286 D287 D288 D289 D290 D291 D292 D293 D294 D295 D296 D297 D298 D299 D300 D301 D302 D303 D304 D305 |
| A66 | 340–342 | Retarded source and attribution | D099 D307 D309 D310 D358 |
| A67 | 344–348 | Free displacement from the integer table | D311 D312 |
| A68 | 350–352 | Quadrupole and duration weights | D100 D315 |
| A69 | 354–359 | Binary response against a common background | D101 D313 D314 D315 |
| A70 | 361–363 | All finite decisions and the common input | D101 D313 D314 |
| A71 | 365–365 | A missing sign | D102 D317 |
| A72 | 367–367 | Uniformity over circular phase | D103 D318 |
| A73 | 369–381 | Stored phase and calibrated local precision | D057 D058 D059 D105 D322 D323 D324 D325 |
| A74 | 382–386 | Protected control and noise on the sensor | D022 D023 D024 D025 D026 D106 D346 D347 D348 D349 |
| A75 | 388–388 | Optimality over all timings | D325 D348 D349 D353 |
| A76 | 390–390 | Robustness at both uncertainty levels | D327 D328 D329 D330 D331 |
| A77 | 393–413 | Verification, availability and declarations |  |

## Supplement

### D001 · A common comparison for finite devices

**Convention** · Lines 233–235

Independent trials, free operations and the information supplied to the experimenter define the model.

### D002 · Processes

**Lean** · Lines 237–243

Trace-preserving recursion, the affine slice and the state obtained by probing all inputs with halves of entangled pairs.

- `ResetBridgeCombCausal.lean` · `QuantumLearning.Reset.Ports.Causal.iff_affine`, `QuantumLearning.Reset.Ports.Causal.realized`
- `ResetBridgeCombBell.lean` · `QuantumLearning.Reset.Ports.bell_ratio`, `QuantumLearning.Reset.Ports.prepared`, `QuantumLearning.Reset.Ports.Causal.state_density`
- `PhasePorts.lean` · `QuantumLearning.CombFactor.portSpace_traceless`
- `PhaseDevice.lean` · `QuantumLearning.CombFactor.portProcess_realized`

### D003 · Experiments

**Lean** · Lines 245–256

The single-copy tester is realizable. Independent normalization defines the larger comparison class.

- `ResetBridgeCombConverse.lean` · `QuantumLearning.Reset.Ports.instrument_iff`
- `ResetBridgeCombPOVM.lean` · `QuantumLearning.Reset.Ports.tester_iff`
- `PhaseBranches.lean` · `QuantumLearning.CombFactor.portTester_iff`
- `PhaseTensor.lean` · `Phase.joint.acceptance`
- `PaperJointPercent.lean` · `QuantumLearning.PaperJoint.eighty_to_fifty_five`, `QuantumLearning.PaperJoint.advantage_to_accuracy`

### D004 · Distances and information

**Lean** · Lines 258–264

Equal priors, one-shot distances for states and channels, pointwise information at a zero and the quadratic example.

- `PaperDetailBoundary.lean` · `QuantumLearning.PaperDetail.quadratic_example`, `QuantumLearning.PaperDetail.equal_priors`, `QuantumLearning.PaperDetail.million_example`
- `ResetBridgeDiamondMax.lean` · `QuantumLearning.Reset.Testing.Diamond.half_diamond`
- `ResetBridgeStateDistance.lean` · `QuantumLearning.Reset.Testing.State.distance`
- `FisherLaw.lean` · `Phase.Metrology.null_law_derivative`, `Phase.Metrology.lawInformation_eq`
- `FisherCurve.lean` · `Phase.Metrology.derivative_zero`

### D005 · What is given to the experimenter

**Convention** · Lines 266–267

Independent trials, free operations and the information supplied to the experimenter define the model.

### D006 · The overlap carried by one qubit

**Lean** · Lines 269–287 · S1

The control realizes the cross block and the tensor bound applies to arbitrary finite records.

- `PhaseBranches.lean` · `QuantumLearning.CombFactor.arms_realized`, `QuantumLearning.CombFactor.Arm.coherence`
- `PhaseStrategy.lean` · `Phase.cross.disk`
- `PhaseTensor.lean` · `Phase.dual.tensor_bound`, `Phase.tensor_bound`
- `WordFamilyTensor.lean` · `QuantumLearning.WordFamily.tensor_bound`
- `PaperWitnessCopies.lean` · `QuantumLearning.PaperWitness.Devices.coherence`
- `ResetBridgeTesterProduct.lean` · `QuantumLearning.Reset.Testing.product`

### D007 · Proof following The overlap carried by one qubit

**Lean** · Lines 289–304

Purification, positive block duality, attainment, phase support and the tensor inequality.

- `PhaseBranches.lean` · `QuantumLearning.CombFactor.portTester_iff`, `QuantumLearning.CombFactor.arms_realized`, `QuantumLearning.CombFactor.Arm.coherence`
- `PhaseStrategy.lean` · `Phase.uniform_tester`, `Phase.block_cauchy`
- `PhaseDual.lean` · `Phase.dual_iff`, `Phase.scaled_proc`
- `PhaseCompact.lean` · `Phase.support_duality`
- `PhaseTensor.lean` · `Phase.dual.tensor_bound`, `Phase.tensor_bound`
- `WordFamilyTensor.lean` · `QuantumLearning.WordFamily.tensor_bound`
- `ResetBridgeTesterProduct.lean` · `QuantumLearning.Reset.Testing.product`

### D008 · Reading the qubit

**Lean** · Lines 306–307

The controlled circuit and the parity experiment have the same bit law. A convex mixture reduces the exposure.

- `PhaseControl.lean` · `QuantumLearning.CombFactor.repeatControl_eq`, `QuantumLearning.CombFactor.branchControl`
- `PhaseReadout.lean` · `QuantumLearning.CombFactor.phaseEffect_measure`
- `PhaseGHZ.lean` · `QuantumLearning.CombFactor.wordProb_born`, `QuantumLearning.CombFactor.evenProb_eq`
- `PhaseProtocols.lean` · `QuantumLearning.CombFactor.protocols_equal`
- `PhaseStrategy.lean` · `Phase.cross.mix`

### D009 · Binary discrimination at a fixed budget

**Lean** · Lines 309–329 · S2

The finite-budget sandwich and the physical quarter guarantee. The introductory comparison to earlier work is a literature reference.

- `PhaseScore.lean` · `Phase.kappa_attained`
- `PhaseSandwich.lean` · `Phase.sandwich`, `Phase.gridSolutions.quarter`, `Phase.quarter`
- `PhaseProtocols.lean` · `QuantumLearning.CombFactor.protocol_quarter`
- `PaperWitnessCopies.lean` · `QuantumLearning.PaperWitness.Devices.positive_gap`, `QuantumLearning.PaperWitness.Devices.parity`

### D010 · Proof following Binary discrimination at a fixed budget

**Lean** · Lines 331–332

The equatorial binary measurement gives the middle inequality. The proof continues in the following three paragraphs.

- `PhaseQuadrature.lean` · `Phase.quadrature_probability`, `Phase.tCross_le_tAll`
- `PhaseSandwich.lean` · `Phase.sandwich`

### D011 · Why a joint test cannot do much better

**Lean** · Lines 334–343

The feasible ball gives the zero-score conclusion. Complex normalization, the disk certificate and the ellipse estimate bound the positive case.

- `PaperDetailZero.lean` · `QuantumLearning.PaperDetail.near`, `QuantumLearning.PaperDetail.zero_contrast`
- `PhaseScore.lean` · `Phase.disk_certificate`
- `PhaseJoint.lean` · `Phase.normalized.affine`, `Phase.joint.outcome_sum`, `Phase.joint.bound_positive`, `Phase.joint.upper`
- `PhaseUpper.lean` · `PhaseUpper.ellipse_schwarz`, `PhaseUpper.outcome_polynomials`

### D012 · How to retain the contrast

**Lean** · Lines 345–355

Dilution and the odd-power estimate retain the required contrast.

- `PhasePower.lean` · `QuantumLearning.Phase.power_lower`
- `PhaseDilution.lean` · `QuantumLearning.Phase.dilution`
- `PhaseSandwich.lean` · `Phase.cross.dilution`, `Phase.tCross_lower`
- `PhaseOddSharp.lean` · `Phase.power_lower_sharp`

### D013 · Computing the design

**Lean** · Lines 357–365

The 32 directions and the scaled block program give the selection and circuit guarantee.

- `PhaseScaled.lean` · `Phase.scaled.parameterization`, `Phase.scaled_attained`
- `PhaseAngles.lean` · `Phase.angle_grid`, `Phase.gridSolutions.guarantee`
- `PhaseSandwich.lean` · `Phase.quarter_arithmetic`
- `PhaseProtocols.lean` · `QuantumLearning.CombFactor.uniform_quarter`

### D014 · Information about a real parameter

**Lean** · Lines 367–369

For two outcomes of probabilities p and 1 − p with derivatives d and −d, the information is d²/[p(1 − p)]. At fixed unit slope the information is unbounded.

- `FisherLaw.lean` · `Phase.Metrology.lawInformation_eq`
- `FisherMoments.lean` · `Phase.Metrology.record_information`
- `PaperAuditQBernoulli.lean` · `QuantumLearning.PaperAuditQ.binary_slope`, `QuantumLearning.PaperAuditQ.rare_event`

### D015 · Two programs, both on one copy

**Lean** · Lines 371–408 · S3

For independent copies, a one-qubit experiment attains at least one ninth of the optimal local scalar Fisher information.

- `FisherDesign.lean` · `Phase.Metrology.first_program_eq`
- `FisherRegular.lean` · `Phase.Metrology.regular_optimum`
- `PhaseCubicSDP.lean` · `Phase.cubicSDP.optimal`
- `ResetBridgeTen.lean` · `QuantumLearning.Reset.Precision.factor_ten`, `QuantumLearning.Reset.Precision.receiver_ten`
- `ResetBridgeLocalize.lean` · `QuantumLearning.Reset.Precision.interval_ten`
- `PaperWitnessCopies.lean` · `QuantumLearning.PaperWitness.Devices.precise`, `QuantumLearning.PaperWitness.Devices.precision_readout`
- `PaperAuditQReport.lean` · `QuantumLearning.PaperAuditQ.least_report`, `QuantumLearning.PaperAuditQ.reported_square`, `QuantumLearning.PaperAuditQ.score_gap`, `QuantumLearning.PaperAuditQ.block_to_measurement`
- `PaperAuditNineList.lean` · `QuantumLearning.Nine.list_nine`
- `PaperAuditNineHomogeneous.lean` · `QuantumLearning.Reset.Precision.bounds_nine`, `QuantumLearning.Reset.Precision.factor_nine`, `QuantumLearning.Reset.Precision.receiver_nine`

### D016 · Why two experiments cover the joint optimum

**Lean** · Lines 410–449

The amplitude recurrence first yields a factor of thirty. The contour estimate supplies the sharper guarantee.

- `FisherEnvelope.lean` · `Phase.Metrology.fisher_envelope_q`
- `FisherConstant.lean` · `Phase.Metrology.coefficient_sum`, `Phase.Metrology.design_slack`
- `FisherThirty.lean` · `Phase.Metrology.two_programs`, `Phase.Metrology.attained_thirty`
- `FisherPhysical.lean` · `Phase.Metrology.physical_thirty`
- `ResetBridgeTen.lean` · `QuantumLearning.Reset.Precision.factor_ten`

### D017 · A sharper bound when the noise has a classical description

**Lean** · Lines 451–461 · S4

The hidden-label bound uses a regular finite label law and positive label information.

- `ResetBridgeLabels.lean` · `QuantumLearning.Reset.Labels.mixture`, `QuantumLearning.Reset.Labels.Source.finite`
- `PaperWitnessCopies.lean` · `QuantumLearning.PaperWitness.Devices.hidden_label`
- `PaperAuditQBernoulli.lean` · `QuantumLearning.PaperAuditQ.strict_label`

### D018 · Proof following A sharper bound when the noise has a classical description

**Lean** · Lines 463–470

Normalize the independent label scores, condition on the remaining labels and project out their scores. This gives the stated information bound.

- `ResetBridgeLabelTensor.lean` · `QuantumLearning.Reset.Labels.Source.product_tangent`, `QuantumLearning.Reset.Labels.Source.moments`
- `ResetBridgeLabelCondition.lean` · `QuantumLearning.Reset.Labels.conditional`, `QuantumLearning.Reset.Labels.splice_derivative`
- `ResetBridgeLabelProjection.lean` · `QuantumLearning.Reset.Labels.Source.accumulated`, `QuantumLearning.Reset.Labels.Source.quadratic`
- `ResetBridgeLabelOptimize.lean` · `QuantumLearning.Reset.Labels.Source.record_finite`
- `ResetBridgeLabels.lean` · `QuantumLearning.Reset.Labels.Source.observable`, `QuantumLearning.Reset.Labels.mixture`

### D019 · An exact design for a noisy phase

**Lean** · Lines 472–488 · S5

The maximum for the specified one-coherence readout, the comparison to all joint records and the two visibility endpoints.

- `ResetBridgeNoiseJoint.lean` · `QuantumLearning.GuardedPhase.Visibility.joint_bound`, `QuantumLearning.GuardedPhase.Visibility.Visible.law`
- `ResetBridgeNoiseFactor.lean` · `QuantumLearning.GuardedPhase.Visibility.finite`, `QuantumLearning.GuardedPhase.Visibility.visibility`
- `ResetBridgeNoiseDesign.lean` · `QuantumLearning.GuardedPhase.Visibility.Visible.deadline`
- `ResetBridgeNoiseExperiment.lean` · `QuantumLearning.GuardedPhase.Visibility.Visible.experimental_maximum`
- `PaperWitnessNoise.lean` · `QuantumLearning.PaperWitness.Noise.noisy`, `QuantumLearning.PaperWitness.Noise.equal_calls`, `QuantumLearning.PaperWitness.Noise.positive`

### D020 · Proof following An exact design for a noisy phase

**Lean** · Lines 490–510

The two-label model, single-use slope and joint bound, angular averaging, maximum over the common angle, the matched unitary, basis limit and the numerical example.

- `ResetBridgeNoiseLabel.lean` · `QuantumLearning.GuardedPhase.Visibility.hidden_information`
- `ResetBridgeNoisePure.lean` · `QuantumLearning.GuardedPhase.Visibility.Pure.derivative_blocks`
- `ResetBridgeNoiseSlope.lean` · `QuantumLearning.GuardedPhase.Visibility.Pure.slope_energy`
- `ResetBridgeNoiseJoint.lean` · `QuantumLearning.GuardedPhase.Visibility.Visible.single`, `QuantumLearning.GuardedPhase.Visibility.joint_bound`
- `ResetBridgeFringeEach.lean` · `QuantumLearning.GuardedPhase.Fringe.each`
- `ResetBridgeNoiseSmooth.lean` · `QuantumLearning.GuardedPhase.Visibility.Angle.average_pair`
- `ResetBridgeNoiseCompact.lean` · `QuantumLearning.GuardedPhase.Visibility.Angle.uniform_maximum`
- `ResetBridgeNoiseScalar.lean` · `QuantumLearning.GuardedPhase.Visibility.profile_maximum`
- `ResetBridgeNoiseInput.lean` · `QuantumLearning.GuardedPhase.Visibility.Encoder.populations`
- `ResetBridgeNoiseGram.lean` · `QuantumLearning.GuardedPhase.Visibility.Encoder.grams`, `QuantumLearning.GuardedPhase.Visibility.Encoder.relation`
- `ResetBridgeNoiseWaves.lean` · `QuantumLearning.GuardedPhase.Visibility.Encoder.identify`
- `ResetBridgeNoiseMatched.lean` · `QuantumLearning.GuardedPhase.Visibility.Encoder.matched`
- `ResetBridgeNoiseBalanced.lean` · `QuantumLearning.GuardedPhase.Visibility.Encoder.sharp`
- `ResetBridgeNoiseFigure.lean` · `QuantumLearning.GuardedPhase.Visibility.Figure.first`, `QuantumLearning.GuardedPhase.Visibility.Figure.contrast`, `QuantumLearning.GuardedPhase.Visibility.Figure.information`, `QuantumLearning.GuardedPhase.Visibility.Figure.contrast_opt`, `QuantumLearning.GuardedPhase.Visibility.Figure.contrast_basis`, `QuantumLearning.GuardedPhase.Visibility.Figure.info_opt`, `QuantumLearning.GuardedPhase.Visibility.Figure.info_basis`

### D021 · When to measure and reset

**Lean** · Lines 512–522

The deadline recurrence, neighboring ratios across the attenuation threshold, divisible budgets and the asymptotic rate.

- `ResetBridgeNoiseBellman.lean` · `QuantumLearning.GuardedPhase.Visibility.bellman_maximum`
- `ResetBridgeNoiseAttainment.lean` · `QuantumLearning.GuardedPhase.Visibility.maximum`
- `ResetBridgeNoiseRatios.lean` · `QuantumLearning.GuardedPhase.Visibility.transition_ratio`, `QuantumLearning.GuardedPhase.Visibility.damped_falls`
- `ResetBridgeNoisePeak.lean` · `QuantumLearning.GuardedPhase.Visibility.rate_peak`
- `ResetBridgeNoiseFiniteRate.lean` · `QuantumLearning.GuardedPhase.Visibility.Visible.divisible`
- `ResetBridgeNoiseLimit.lean` · `QuantumLearning.GuardedPhase.Visibility.reset_rate`

### D022 · Where is the phase being lost?

**Lean** · Lines 524–559 · S6

A protected control with heterogeneous phase slopes and noise. The conclusion applies to a single retained coherence.

- `GuardedPhaseProtected.lean` · `QuantumLearning.GuardedPhase.protected_optimum`
- `GuardedPhaseLaw.lean` · `QuantumLearning.GuardedPhase.protected_law`
- `GuardedPhaseFinite.lean` · `QuantumLearning.GuardedPhase.finite_joint`
- `GuardedPhaseSharp.lean` · `QuantumLearning.GuardedPhase.universal_sharp`
- `PaperWitnessNoise.lean` · `QuantumLearning.PaperWitness.Noise.unequal_calls`, `QuantumLearning.PaperWitness.Noise.stationary`, `QuantumLearning.PaperWitness.Noise.attained`

### D023 · Proof following Where is the phase being lost?

**Lean** · Lines 561–562

Bound the contribution of each factor, choose the admissible strength and read a common quadrature.

- `GuardedPhaseLens.lean` · `QuantumLearning.GuardedPhase.local_strength`
- `GuardedPhaseCoherence.lean` · `QuantumLearning.GuardedPhase.coherence_controls`
- `GuardedPhaseArms.lean` · `QuantumLearning.GuardedPhase.phase_block`
- `GuardedPhaseMeasurement.lean` · `QuantumLearning.GuardedPhase.imaginary_measurement`
- `GuardedPhaseProtected.lean` · `QuantumLearning.GuardedPhase.protected_realize`

### D024 · A product inequality

**Lean** · Lines 564–588

The strengths are uniquely determined when at least three positive slopes remain. Uniqueness of the balanced weights is a separate result.

- `GuardedPhaseProduct.lean` · `QuantumLearning.GuardedPhase.merge_gap`, `QuantumLearning.GuardedPhase.weighted_product`, `QuantumLearning.GuardedPhase.weighted_product_eq`
- `GuardedPhaseBound.lean` · `QuantumLearning.GuardedPhase.product_bound`, `QuantumLearning.GuardedPhase.balanced_attains`
- `GuardedPhaseStationary.lean` · `QuantumLearning.GuardedPhase.stationary_iff_max`
- `GuardedPhaseOptimum.lean` · `QuantumLearning.GuardedPhase.balanced_unique`, `QuantumLearning.GuardedPhase.max_min`, `QuantumLearning.GuardedPhase.stationary_unique`

### D025 · The joint bound

**Lean** · Lines 590–608

Conditioning on every other label yields both displayed inequalities for a standardized statistic. The same argument bounds the unrestricted Fisher information for unequal visibilities. The finite-factor proof includes one call.

- `GuardedPhaseFrame.lean` · `QuantumLearning.GuardedPhase.fisher_relaxed`
- `GuardedPhaseQubit.lean` · `QuantumLearning.GuardedPhase.unrestricted_upper`
- `GuardedPhaseEnvelope.lean` · `QuantumLearning.GuardedPhase.supporting_inequality`
- `GuardedPhaseFinite.lean` · `QuantumLearning.GuardedPhase.finite_bound`, `QuantumLearning.GuardedPhase.finite_joint`
- `PaperAuditLabelProduct.lean` · `QuantumLearning.PaperAudit.Independent.nonnegative`, `QuantumLearning.PaperAudit.Independent.factor`, `QuantumLearning.PaperAudit.Independent.mass`, `QuantumLearning.PaperAudit.Independent.independent_expansion`, `QuantumLearning.PaperAudit.Independent.selected_product`
- `PaperAuditLabelMoments.lean` · `QuantumLearning.PaperAudit.Independent.cross_score`, `QuantumLearning.PaperAudit.Independent.square_mean`
- `PaperAuditLabelReplace.lean` · `QuantumLearning.PaperAudit.Independent.replace_one`, `QuantumLearning.PaperAudit.Independent.replace_scored`
- `PaperAuditLabelCondition.lean` · `QuantumLearning.PaperAudit.Independent.conditioned`, `QuantumLearning.PaperAudit.Independent.single_law`
- `PaperAuditLabelProjection.lean` · `QuantumLearning.PaperAudit.Independent.expect_linear`, `QuantumLearning.PaperAudit.Independent.expect_predicted`, `QuantumLearning.PaperAudit.Independent.prediction_bound`
- `PaperAuditLabelSeparate.lean` · `QuantumLearning.PaperAudit.Independent.separate_scores`, `QuantumLearning.PaperAudit.Independent.residual`
- `PaperAuditLabelBound.lean` · `QuantumLearning.PaperAudit.Independent.information_from_labels`, `QuantumLearning.PaperAudit.Independent.by_conditioning`
- `PaperAuditLabelUnit.lean` · `QuantumLearning.PaperAudit.Independent.standard_sq`, `QuantumLearning.PaperAudit.Independent.unit_residual`, `QuantumLearning.PaperAudit.Independent.unit_vector`

### D026 · Why the fractions cannot be increased

**Lean** · Lines 610–616

The number of calls is fixed in the small-visibility limit. The proof for fixed visibility uses a symmetric spin input and computes the derivative and second moment after the channel. The reset ratio is a separate limit.

- `GuardedPhaseIndependent.lean` · `QuantumLearning.GuardedPhase.independent_lower`
- `GuardedPhaseSharp.lean` · `QuantumLearning.GuardedPhase.finite_sharp`, `QuantumLearning.GuardedPhase.factor_limit`, `QuantumLearning.GuardedPhase.universal_sharp`
- `PaperAuditQLimits.lean` · `QuantumLearning.PaperAuditQ.small_visibility_ratio`, `QuantumLearning.PaperAuditQ.small_visibility_limit`, `QuantumLearning.PaperAuditQ.fraction_limit`, `QuantumLearning.PaperAuditQ.fixed_visibility_protected`, `QuantumLearning.PaperAuditQ.uncapped_reset_rate`, `QuantumLearning.PaperAuditQ.rounded_reset_bounds`, `QuantumLearning.PaperAuditQ.reset_fraction_limit`
- `PaperAuditQSpinPort.lean` · `QuantumLearning.PaperAuditQ.Spin.completeness`, `QuantumLearning.PaperAuditQ.Spin.normalized_pair`, `QuantumLearning.PaperAuditQ.Spin.reduce_pair`, `QuantumLearning.PaperAuditQ.Spin.nominal_pair`, `QuantumLearning.PaperAuditQ.Spin.derivative_pair`
- `PaperAuditQSpinTester.lean` · `QuantumLearning.PaperAuditQ.Spin.bit_ext`, `QuantumLearning.PaperAuditQ.Spin.bit_flip`, `QuantumLearning.PaperAuditQ.Spin.effect_pos`, `QuantumLearning.PaperAuditQ.Spin.cross_apply`, `QuantumLearning.PaperAuditQ.Spin.expand`, `QuantumLearning.PaperAuditQ.Spin.total_term`, `QuantumLearning.PaperAuditQ.Spin.normalized`
- `PaperAuditQSpinMoments.lean` · `QuantumLearning.PaperAuditQ.Spin.unit_sign`, `QuantumLearning.PaperAuditQ.Spin.kernel_moments`, `QuantumLearning.PaperAuditQ.Spin.total_weight`, `QuantumLearning.PaperAuditQ.Spin.weight_marked`, `QuantumLearning.PaperAuditQ.Spin.one_site`, `QuantumLearning.PaperAuditQ.Spin.perturb_mean`, `QuantumLearning.PaperAuditQ.Spin.correlation`, `QuantumLearning.PaperAuditQ.Spin.output_second`
- `PaperAuditQSpinLaw.lean` · `QuantumLearning.PaperAuditQ.Spin.nominal_entry`, `QuantumLearning.PaperAuditQ.Spin.slot_entry`, `QuantumLearning.PaperAuditQ.Spin.expand_rp`, `QuantumLearning.PaperAuditQ.Spin.nominal_law`, `QuantumLearning.PaperAuditQ.Spin.derivative_law`, `QuantumLearning.PaperAuditQ.Spin.measured_second`, `QuantumLearning.PaperAuditQ.Spin.measured_slope`, `QuantumLearning.PaperAuditQ.Spin.positive_law`, `QuantumLearning.PaperAuditQ.Spin.information_inequality`, `QuantumLearning.PaperAuditQ.Spin.joint_lower`
- `PaperAuditQSpinLayers.lean` · `QuantumLearning.PaperAuditQ.Spin.sum_levels`, `QuantumLearning.PaperAuditQ.Spin.sum_window`, `QuantumLearning.PaperAuditQ.Spin.sign_sum`, `QuantumLearning.PaperAuditQ.Spin.flip_twice`, `QuantumLearning.PaperAuditQ.Spin.count_edges`, `QuantumLearning.PaperAuditQ.Spin.layer_mass`, `QuantumLearning.PaperAuditQ.Spin.band_normalized`, `QuantumLearning.PaperAuditQ.Spin.band_spread`, `QuantumLearning.PaperAuditQ.Spin.edge_strength`, `QuantumLearning.PaperAuditQ.Spin.band_response`
- `PaperAuditQSpinEstimate.lean` · `QuantumLearning.PaperAuditQ.Spin.center_normalized`, `QuantumLearning.PaperAuditQ.Spin.center_spread`, `QuantumLearning.PaperAuditQ.Spin.center_response`, `QuantumLearning.PaperAuditQ.Spin.finite_bound`
- `PaperAuditQSpinLimit.lean` · `QuantumLearning.PaperAuditQ.Spin.upper_rate`, `QuantumLearning.PaperAuditQ.Spin.width_limits`, `QuantumLearning.PaperAuditQ.Spin.spin_rate`, `QuantumLearning.PaperAuditQ.Spin.halfWidth_limits`, `QuantumLearning.PaperAuditQ.Spin.fixed_visibility_joint`
- `PaperAuditQSpinFraction.lean` · `QuantumLearning.PaperAuditQ.Spin.protected_fraction`, `QuantumLearning.PaperAuditQ.Spin.reset_fraction`, `QuantumLearning.PaperAuditQ.Spin.iterated_reset_limit`, `QuantumLearning.PaperAuditQ.Spin.independent_fraction`
- `PaperAuditQSpinVariance.lean` · `QuantumLearning.PaperAuditQ.Spin.centered_sum`, `QuantumLearning.PaperAuditQ.Spin.output_zero`, `QuantumLearning.PaperAuditQ.Spin.variance`

### D027 · Choosing the devices during the experiment

**Lean** · Lines 618–653 · S7

For a fixed budget I can choose one experiment for binary discrimination and another for local estimation. The guaranteed fractions are 1/5 and 1/9. A recorded random choice preserves 1/(9p) of the directional optimum simultaneously in all directions for p parameters. The fraction for a specified Fisher matrix of positive rank r is 1/(9r).

- `WordBinaryChoice.lean` · `QuantumLearning.WordBinary.family_sixth`
- `WordBinaryNetwork.lean` · `QuantumLearning.WordBinary.network_sixth`
- `WordFamilyTen.lean` · `QuantumLearning.WordFamily.Design.guarantee`
- `WordFamilyReceiver.lean` · `QuantumLearning.WordFamily.circuit_ten`
- `WordFamilyList.lean` · `QuantumLearning.WordFamily.list_ten`
- `PaperJointDesign.lean` · `QuantumLearning.PaperJoint.two_tasks`
- `PaperWitnessSelection.lean` · `QuantumLearning.PaperWitness.Devices.fixed_binary`, `QuantumLearning.PaperWitness.Devices.information`, `QuantumLearning.PaperWitness.Devices.positive_thresholds`
- `PaperWitnessDevices.lean` · `QuantumLearning.PaperWitness.Devices.signal`, `QuantumLearning.PaperWitness.Devices.binary_pos`, `QuantumLearning.PaperWitness.Devices.fisher_pos`
- `PaperJointPercent.lean` · `QuantumLearning.PaperJoint.advantage_to_accuracy`, `QuantumLearning.PaperJoint.eighty_to_fifty_five`
- `PaperAuditWordDual.lean` · `QuantumLearning.PaperAudit.Output.positive`, `QuantumLearning.PaperAudit.Output.move`, `QuantumLearning.PaperAudit.Output.total`
- `PaperAuditWordOutput.lean` · `QuantumLearning.PaperAudit.Output.read`
- `PaperAuditWordLift.lean` · `QuantumLearning.PaperAudit.Output.induced_law`, `QuantumLearning.PaperAudit.Output.lift`
- `PaperAuditWordPin.lean` · `QuantumLearning.PaperAudit.Output.pin_pos`, `QuantumLearning.PaperAudit.Output.pin_one`, `QuantumLearning.PaperAudit.Output.pin_trace`, `QuantumLearning.PaperAudit.Output.recover`
- `PaperAuditWordReadout.lean` · `QuantumLearning.PaperAudit.Output.equivalent`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.fixed_estimation`
- `PaperAuditPathRead.lean` · `QuantumLearning.PathRead.effect_pos`, `QuantumLearning.PathRead.full_trace`, `QuantumLearning.PathRead.read_bit`, `QuantumLearning.PathRead.valid`
- `PaperAuditPathSignal.lean` · `QuantumLearning.PathRead.legal`, `QuantumLearning.PathRead.choice`, `QuantumLearning.PathRead.information_eq`, `QuantumLearning.PathRead.terminal_information`
- `PaperAuditNinePhysical.lean` · `QuantumLearning.RepeatedReadout.fixed_ninth`
- `PaperAuditNineChoice.lean` · `QuantumLearning.Nine.nine_values`, `QuantumLearning.Nine.upper_nine`, `QuantumLearning.Nine.nine`, `QuantumLearning.Nine.guarantee_nine`, `QuantumLearning.Nine.fixed_choice_nine`
- `PaperAuditFifthBudget.lean` · `QuantumLearning.Fifth.allowance_pos`, `QuantumLearning.Fifth.line_bound`, `QuantumLearning.Fifth.support_bound`
- `PaperAuditFifthCubic.lean` · `QuantumLearning.Fifth.ellipse_cartesian`, `QuantumLearning.Fifth.flatten_ellipse`
- `PaperAuditFifthSeries.lean` · `QuantumLearning.Fifth.sinh_modulus`, `QuantumLearning.Fifth.remainder_modulus`, `QuantumLearning.Fifth.coupled`
- `PaperAuditFifthDisk.lean` · `QuantumLearning.Fifth.enlarged_disk`, `QuantumLearning.Fifth.exp_budget`, `QuantumLearning.Fifth.exp_short`
- `PaperAuditFifthFactor.lean` · `QuantumLearning.Fifth.coefficient_bound`, `QuantumLearning.Fifth.base_one`, `QuantumLearning.Fifth.factor`
- `PaperAuditFifthSchwarz.lean` · `QuantumLearning.Fifth.ellipse_odd`, `QuantumLearning.Fifth.ellipse_schwarz`, `QuantumLearning.Fifth.signed_bound`
- `PaperAuditFifthPolynomial.lean` · `QuantumLearning.Fifth.output_disk`, `QuantumLearning.Fifth.output_ellipse`, `QuantumLearning.Fifth.test_upper`
- `PaperAuditFifthPrice.lean` · `QuantumLearning.Fifth.break_budget`, `QuantumLearning.Fifth.angle`
- `PaperAuditFifthAdjustment.lean` · `QuantumLearning.Fifth.price_pos`, `QuantumLearning.Fifth.price_small`, `QuantumLearning.Fifth.move_left`, `QuantumLearning.Fifth.adjusted_of_real`, `QuantumLearning.Fifth.energy_credit`
- `PaperAuditFifthProgram.lean` · `QuantumLearning.Fifth.allowance_continuous`, `QuantumLearning.Fifth.scaleEq_smul`, `QuantumLearning.Fifth.Ray.positive`, `QuantumLearning.Fifth.Ray.recover`, `QuantumLearning.Fifth.Ray.parameterization`, `QuantumLearning.Fifth.Ray.values`, `QuantumLearning.Fifth.Ray.attained`
- `PaperAuditFifthCredit.lean` · `QuantumLearning.Fifth.discount`, `QuantumLearning.Fifth.tangent`, `QuantumLearning.Fifth.charge_bound`, `QuantumLearning.Fifth.slot_upper`
- `PaperAuditFifthRotate.lean` · `QuantumLearning.Fifth.weight_rotate`, `QuantumLearning.Fifth.baseline`, `QuantumLearning.Fifth.adjust`
- `PaperAuditFifthTarget.lean` · `QuantumLearning.Fifth.target_max`, `QuantumLearning.Fifth.increasing`
- `PaperAuditFifthAccumulation.lean` · `QuantumLearning.Fifth.charge_mono`, `QuantumLearning.Fifth.range_portion`, `QuantumLearning.Fifth.penalty_nonneg`, `QuantumLearning.Fifth.total_charge`, `QuantumLearning.Fifth.product_discount`
- `PaperAuditFifthProjection.lean` · `QuantumLearning.Fifth.contrast_eq`, `QuantumLearning.Fifth.projected`, `QuantumLearning.Fifth.improve`
- `PaperAuditFifthMargin.lean` · `QuantumLearning.Fifth.margin_pos`
- `PaperAuditFifthChord.lean` · `QuantumLearning.Fifth.endpoint_one`, `QuantumLearning.Fifth.endpoint_zero`, `QuantumLearning.Fifth.chord`
- `PaperAuditFifthSine.lean` · `QuantumLearning.Fifth.exp_lower`, `QuantumLearning.Fifth.sin_lower`
- `PaperAuditFifthVisibility.lean` · `QuantumLearning.Fifth.sin_factor_nonneg`, `QuantumLearning.Fifth.vis_bound`
- `PaperAuditFifthExposure.lean` · `QuantumLearning.Fifth.exposure_ok`, `QuantumLearning.Fifth.gap_fifth`
- `PaperAuditFifthDesign.lean` · `QuantumLearning.Fifth.fitted_gap`, `QuantumLearning.Fifth.realize_gap`, `QuantumLearning.Fifth.design_fifth`
- `PaperAuditFifthChoice.lean` · `QuantumLearning.Fifth.trivial_gap`, `QuantumLearning.Fifth.family_fifth`, `QuantumLearning.Fifth.comparison`
- `PaperAuditFifthNetwork.lean` · `QuantumLearning.Fifth.network_fifth`
- `PaperAuditFifthGrid.lean` · `QuantumLearning.Fifth.optimum_exists`, `QuantumLearning.Fifth.projected_max`
- `PaperAuditFifthWinner.lean` · `QuantumLearning.Fifth.grid_price`, `QuantumLearning.Fifth.grid_design`
- `PaperAuditSeveralAll.lean` · `QuantumLearning.Several.Fisher.experiment`, `QuantumLearning.Several.Fisher.every_direction`
- `PaperAuditSeveralAxes.lean` · `QuantumLearning.Several.Fisher.along`, `QuantumLearning.Several.Fisher.rich`
- `PaperAuditSeveralBit.lean` · `QuantumLearning.Several.Fisher.bit_diag`, `QuantumLearning.Several.Fisher.bit_proc`, `QuantumLearning.Several.Fisher.bit_trace`, `QuantumLearning.Several.Fisher.classicalBit_traceless`, `QuantumLearning.Several.Fisher.source_proc`
- `PaperAuditSeveralCeiling.lean` · `QuantumLearning.Several.Fisher.sensor_law`, `QuantumLearning.Several.Fisher.budget`, `QuantumLearning.Several.Fisher.ceiling`
- `PaperAuditSeveralCoin.lean` · `QuantumLearning.Several.Fisher.toss_zero`, `QuantumLearning.Several.Fisher.toss_line`, `QuantumLearning.Several.Fisher.toss_value`, `QuantumLearning.Several.Fisher.toss_axes`
- `PaperAuditSeveralCompact.lean` · `QuantumLearning.Several.Fisher.reconstruct`, `QuantumLearning.Several.Fisher.compact`
- `PaperAuditSeveralCover.lean` · `QuantumLearning.Several.Fisher.covering`
- `PaperAuditSeveralDimension.lean` · `QuantumLearning.Several.Fisher.null_of_rank`, `QuantumLearning.Several.Fisher.parameters`
- `PaperAuditSeveralEnvelope.lean` · `QuantumLearning.Several.Fisher.at_most_parameters`, `QuantumLearning.Several.Fisher.touches`, `QuantumLearning.Several.Fisher.flat`
- `PaperAuditSeveralExchange.lean` · `QuantumLearning.Several.Fisher.uniform_row`, `QuantumLearning.Several.Fisher.uniform_rows`
- `PaperAuditSeveralForm.lean` · `QuantumLearning.Several.Fisher.projected`, `QuantumLearning.Several.Fisher.cancel`, `QuantumLearning.Several.Fisher.compare`
- `PaperAuditSeveralInspect.lean` · `QuantumLearning.Several.Fisher.inspect_worth`, `QuantumLearning.Several.Fisher.inspect_axis`, `QuantumLearning.Several.Fisher.expert`, `QuantumLearning.Several.Fisher.balanced`
- `PaperAuditSeveralLimit.lean` · `QuantumLearning.Several.Fisher.limit_share`, `QuantumLearning.Several.Fisher.qubit_limit`, `QuantumLearning.Several.Fisher.joint_obstruction`
- `PaperAuditSeveralMatrix.lean` · `QuantumLearning.Several.Fisher.nonnegative`, `QuantumLearning.Several.Fisher.matrix_bound`, `QuantumLearning.Several.Fisher.represented`
- `PaperAuditSeveralMaximum.lean` · `QuantumLearning.Several.Fisher.toss_estimate`, `QuantumLearning.Several.Fisher.greatest`
- `PaperAuditSeveralMeasure.lean` · `QuantumLearning.Several.Fisher.bit_read`, `QuantumLearning.Several.Fisher.inspection`, `QuantumLearning.Several.Fisher.inspect_law`
- `PaperAuditSeveralMixture.lean` · `QuantumLearning.Several.Fisher.lottery`, `QuantumLearning.Several.Fisher.slopes`, `QuantumLearning.Several.Fisher.design`, `QuantumLearning.Several.Fisher.draw`, `QuantumLearning.Several.Fisher.whole`
- `PaperAuditSeveralPlan.lean` · `QuantumLearning.Several.Fisher.plan`
- `PaperAuditSeveralPrograms.lean` · `QuantumLearning.Several.Fisher.design_all`
- `PaperAuditSeveralRank.lean` · `QuantumLearning.Several.Fisher.retain`
- `PaperAuditSeveralRegister.lean` · `QuantumLearning.Several.Fisher.exact_loss`
- `PaperAuditSeveralScore.lean` · `QuantumLearning.Several.Fisher.decompose`, `QuantumLearning.Several.Fisher.row`, `QuantumLearning.Several.Fisher.direction`, `QuantumLearning.Several.Fisher.score_joint`
- `PaperAuditSeveralSensor.lean` · `QuantumLearning.Several.Fisher.one_tensor`, `QuantumLearning.Several.Fisher.effect_law`, `QuantumLearning.Several.Fisher.effect_sign`
- `PaperAuditSeveralSharp.lean` · `QuantumLearning.Several.Fisher.sharp`
- `PaperAuditSeveralSpanning.lean` · `QuantumLearning.Several.Fisher.separates`, `QuantumLearning.Several.Fisher.restricted`
- `PaperAuditSeveralUniversal.lean` · `QuantumLearning.Several.Fisher.implement`, `QuantumLearning.Several.Fisher.universal`
- `ListMenu.lean` · `QuantumLearning.FifthSearch.legal`, `QuantumLearning.FifthSearch.score`, `QuantumLearning.FifthSearch.returned_bound`
- `ListFee.lean` · `QuantumLearning.FifthSearch.fee_pos`, `QuantumLearning.FifthSearch.full`, `QuantumLearning.FifthSearch.available`, `QuantumLearning.FifthSearch.ratio_eq`
- `ListDirections.lean` · `QuantumLearning.FifthSearch.grid_witness`
- `ListWinner.lean` · `QuantumLearning.FifthSearch.best_score`, `QuantumLearning.FifthSearch.search_price`, `QuantumLearning.FifthSearch.search_target`
- `ListExact.lean` · `QuantumLearning.FifthSearch.choice_one`, `QuantumLearning.FifthSearch.exact_search`
- `ListTime.lean` · `QuantumLearning.FifthSearch.loss_price`, `QuantumLearning.FifthSearch.time_ok`
- `ListVisibility.lean` · `QuantumLearning.FifthSearch.small_sine`, `QuantumLearning.FifthSearch.reduced_visibility`
- `ListMeasured.lean` · `QuantumLearning.FifthSearch.scaled_gap`, `QuantumLearning.FifthSearch.adjust_price`, `QuantumLearning.FifthSearch.measured`
- `ListCertificate.lean` · `QuantumLearning.FifthSearch.nonnegative_score`, `QuantumLearning.FifthSearch.implement_mark`, `QuantumLearning.FifthSearch.mark_bounds`
- `ListPhysical.lean` · `QuantumLearning.FifthSearch.scale_search`, `QuantumLearning.FifthSearch.broad_range`

### D028 · What to compute

**Lean** · Lines 655–676

Averaging the overlaps in the identical-slot case reduces the phase design to the one-copy program.

- `WordBinaryUpper.lean` · `QuantumLearning.WordBinary.upper`
- `WordBinaryMatrix.lean` · `QuantumLearning.WordBinary.design_sixth`
- `WordFamilyUpper.lean` · `QuantumLearning.WordFamily.Test.information_le`
- `WordFamilyTen.lean` · `QuantumLearning.WordFamily.ten`
- `ResetBridgeTen.lean` · `QuantumLearning.Reset.Precision.factor_ten`
- `ResetBridgeAveragePhase.lean` · `QuantumLearning.Reset.Precision.phase_shrink`, `QuantumLearning.Reset.Precision.word_information`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.fixed_estimation`
- `PaperAuditNineTest.lean` · `QuantumLearning.Nine.certificate_nine`, `QuantumLearning.Nine.fisher_lt_nine`, `QuantumLearning.Nine.fisher_le_nine`, `QuantumLearning.Nine.information_le_nine`
- `PaperAuditNineChoice.lean` · `QuantumLearning.Nine.nine_values`, `QuantumLearning.Nine.upper_nine`, `QuantumLearning.Nine.nine`, `QuantumLearning.Nine.guarantee_nine`, `QuantumLearning.Nine.fixed_choice_nine`
- `PaperAuditNinePhysical.lean` · `QuantumLearning.RepeatedReadout.fixed_ninth`

### D029 · Reading unequal signals

**Lean** · Lines 678–698

The interpolation is common to both alternatives. The coherence is read once after the fixed sequence.

- `WordArmsDilution.lean` · `QuantumLearning.WordArms.assignment`
- `WordBinaryAffine.lean` · `QuantumLearning.WordBinary.interpolate_plus`, `QuantumLearning.WordBinary.interpolate_minus`
- `WordBinaryProduct.lean` · `QuantumLearning.WordBinary.contrast`
- `WordBinaryMatrix.lean` · `QuantumLearning.WordBinary.design_gap`

### D030 · Where the restriction matters

**Convention** · Lines 700–701

The difference between the fixed menu and a decision to stop with a fresh budget is a model distinction.

- `WordFamilyList.lean` · `QuantumLearning.WordFamily.list_ten`

### D031 · Do I have to search all the sequences?

**Lean** · Lines 703–721 · S8

For a certified fraction α of the best additive score the discrimination and estimation guarantees are α/5 and α²/9, respectively. The search counts include a budget of one million calls.

- `WordSelectionScheduleBound.lean` · `QuantumLearning.WordSelection.Local.guarantee`
- `WordSelectionBinaryNetwork.lean` · `QuantumLearning.WordSelection.binary_physical`
- `WordSelectionFisherNetwork.lean` · `QuantumLearning.WordSelection.estimated`
- `WordSelectionQueryCount.lean` · `QuantumLearning.WordSelection.call_numbers`
- `WordSelectionMillion.lean` · `QuantumLearning.WordSelection.million`
- `PaperWitnessSelection.lean` · `QuantumLearning.PaperWitness.Devices.scheduled_binary`, `QuantumLearning.PaperWitness.Devices.information`, `QuantumLearning.PaperWitness.Devices.imperfect`, `QuantumLearning.PaperWitness.Devices.positive_thresholds`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.scheduled_estimation`
- `PaperAuditNineSearch.lean` · `QuantumLearning.Nine.score_nine`, `QuantumLearning.Nine.selected_nine`, `QuantumLearning.Nine.fisher_ninth`
- `PaperAuditNineSchedule.lean` · `QuantumLearning.RepeatedReadout.scheduled_ninth`
- `PaperAuditNineCircuit.lean` · `QuantumLearning.WordSelection.estimated_ninth`
- `PaperAuditFifthProgram.lean` · `QuantumLearning.Fifth.allowance_continuous`, `QuantumLearning.Fifth.scaleEq_smul`, `QuantumLearning.Fifth.Ray.positive`, `QuantumLearning.Fifth.Ray.recover`, `QuantumLearning.Fifth.Ray.parameterization`, `QuantumLearning.Fifth.Ray.values`, `QuantumLearning.Fifth.Ray.attained`
- `PaperAuditFifthGrid.lean` · `QuantumLearning.Fifth.optimum_exists`, `QuantumLearning.Fifth.projected_max`
- `PaperAuditFifthWinner.lean` · `QuantumLearning.Fifth.grid_price`, `QuantumLearning.Fifth.grid_design`
- `PaperAuditFifthTarget.lean` · `QuantumLearning.Fifth.target_max`, `QuantumLearning.Fifth.increasing`
- `ListMenu.lean` · `QuantumLearning.FifthSearch.legal`, `QuantumLearning.FifthSearch.score`, `QuantumLearning.FifthSearch.returned_bound`
- `ListFee.lean` · `QuantumLearning.FifthSearch.fee_pos`, `QuantumLearning.FifthSearch.full`, `QuantumLearning.FifthSearch.available`, `QuantumLearning.FifthSearch.ratio_eq`
- `ListDirections.lean` · `QuantumLearning.FifthSearch.grid_witness`
- `ListWinner.lean` · `QuantumLearning.FifthSearch.best_score`, `QuantumLearning.FifthSearch.search_price`, `QuantumLearning.FifthSearch.search_target`
- `ListExact.lean` · `QuantumLearning.FifthSearch.choice_one`, `QuantumLearning.FifthSearch.exact_search`
- `PaperAuditFifthAdjustment.lean` · `QuantumLearning.Fifth.price_pos`, `QuantumLearning.Fifth.price_small`, `QuantumLearning.Fifth.move_left`, `QuantumLearning.Fifth.adjusted_of_real`, `QuantumLearning.Fifth.energy_credit`
- `PaperAuditFifthCredit.lean` · `QuantumLearning.Fifth.discount`, `QuantumLearning.Fifth.tangent`, `QuantumLearning.Fifth.charge_bound`, `QuantumLearning.Fifth.slot_upper`
- `PaperAuditFifthRotate.lean` · `QuantumLearning.Fifth.weight_rotate`, `QuantumLearning.Fifth.baseline`, `QuantumLearning.Fifth.adjust`
- `PaperAuditFifthAccumulation.lean` · `QuantumLearning.Fifth.charge_mono`, `QuantumLearning.Fifth.range_portion`, `QuantumLearning.Fifth.penalty_nonneg`, `QuantumLearning.Fifth.total_charge`, `QuantumLearning.Fifth.product_discount`
- `PaperAuditFifthProjection.lean` · `QuantumLearning.Fifth.contrast_eq`, `QuantumLearning.Fifth.projected`, `QuantumLearning.Fifth.improve`
- `PaperAuditFifthPrice.lean` · `QuantumLearning.Fifth.break_budget`, `QuantumLearning.Fifth.angle`
- `ListTime.lean` · `QuantumLearning.FifthSearch.loss_price`, `QuantumLearning.FifthSearch.time_ok`
- `ListVisibility.lean` · `QuantumLearning.FifthSearch.small_sine`, `QuantumLearning.FifthSearch.reduced_visibility`
- `ListMeasured.lean` · `QuantumLearning.FifthSearch.scaled_gap`, `QuantumLearning.FifthSearch.adjust_price`, `QuantumLearning.FifthSearch.measured`
- `PaperAuditFifthSine.lean` · `QuantumLearning.Fifth.exp_lower`, `QuantumLearning.Fifth.sin_lower`
- `PaperAuditFifthFactor.lean` · `QuantumLearning.Fifth.coefficient_bound`, `QuantumLearning.Fifth.base_one`, `QuantumLearning.Fifth.factor`
- `PaperAuditFifthExposure.lean` · `QuantumLearning.Fifth.exposure_ok`, `QuantumLearning.Fifth.gap_fifth`
- `PaperAuditFifthDesign.lean` · `QuantumLearning.Fifth.fitted_gap`, `QuantumLearning.Fifth.realize_gap`, `QuantumLearning.Fifth.design_fifth`
- `PaperAuditFifthChoice.lean` · `QuantumLearning.Fifth.trivial_gap`, `QuantumLearning.Fifth.family_fifth`, `QuantumLearning.Fifth.comparison`
- `PaperAuditFifthChord.lean` · `QuantumLearning.Fifth.endpoint_one`, `QuantumLearning.Fifth.endpoint_zero`, `QuantumLearning.Fifth.chord`
- `PaperAuditFifthNetwork.lean` · `QuantumLearning.Fifth.network_fifth`
- `PaperAuditFifthMargin.lean` · `QuantumLearning.Fifth.margin_pos`
- `PaperAuditFifthVisibility.lean` · `QuantumLearning.Fifth.sin_factor_nonneg`, `QuantumLearning.Fifth.vis_bound`
- `ListCertificate.lean` · `QuantumLearning.FifthSearch.nonnegative_score`, `QuantumLearning.FifthSearch.implement_mark`, `QuantumLearning.FifthSearch.mark_bounds`
- `ListPhysical.lean` · `QuantumLearning.FifthSearch.scale_search`, `QuantumLearning.FifthSearch.broad_range`
- `ListScale.lean` · `QuantumLearning.FifthSearch.mag_step`, `QuantumLearning.FifthSearch.mag_sufficient`, `QuantumLearning.FifthSearch.worth_test`, `QuantumLearning.FifthSearch.bisect`
- `ListQueries.lean` · `QuantumLearning.FifthSearch.solve_price`, `QuantumLearning.FifthSearch.queries`, `QuantumLearning.FifthSearch.total`, `QuantumLearning.FifthSearch.starting_scale`, `QuantumLearning.FifthSearch.million_count`
- `ListCalls.lean` · `QuantumLearning.FifthSearch.cache_value`, `QuantumLearning.FifthSearch.cached_trace`, `QuantumLearning.FifthSearch.all_queries`
- `ListExamples.lean` · `QuantumLearning.FifthSearch.batch_count`, `QuantumLearning.FifthSearch.selection_bound`, `QuantumLearning.FifthSearch.fractions`, `QuantumLearning.FifthSearch.examples`

### D032 · How often should I repeat the experiment?

**Lean** · Lines 723–749 · S9

One fixed design for all error levels, with only a classical record between successive copies.

- `WordDistanceHundred.lean` · `QuantumLearning.WordDistance.hundred`
- `WordDistanceCost.lean` · `QuantumLearning.WordDistance.cost`
- `WordDistanceConfidence.lean` · `QuantumLearning.WordDistance.every_confidence`
- `WordDistanceExample.lean` · `QuantumLearning.WordDistance.two_coins`
- `PaperWitnessConfidence.lean` · `QuantumLearning.PaperWitness.Confidence.separated`, `QuantumLearning.PaperWitness.Confidence.competition`, `QuantumLearning.PaperWitness.Confidence.enough`, `QuantumLearning.PaperWitness.Confidence.chosen`
- `PaperAuditQRepeat.lean` · `QuantumLearning.RepeatedReadout.fixed_confidence`, `QuantumLearning.RepeatedReadout.local_law`, `QuantumLearning.RepeatedReadout.bit_law`, `QuantumLearning.RepeatedReadout.implement`

### D033 · Choosing the input before choosing the measurement

**Lean** · Lines 751–775 · S10

One input suffices for the pair of assignments. The readout can depend on the target output map.

- `WordSpectralOneInput.lean` · `QuantumLearning.WordSpectral.Pair.one_input`
- `WordSpectralQuantum.lean` · `QuantumLearning.WordSpectral.Universal.quantum`
- `WordSpectralTwo.lean` · `QuantumLearning.WordSpectral.two_unitaries`
- `WordSpectralFamilyOutput.lean` · `QuantumLearning.WordSpectral.two_assignments`
- `WordSpectralFamilyRoot.lean` · `QuantumLearning.WordSpectral.Allowed.read`
- `PaperWitnessSpectral.lean` · `QuantumLearning.PaperWitness.Spectral.first`, `QuantumLearning.PaperWitness.Spectral.second`, `QuantumLearning.PaperWitness.Spectral.pure`, `QuantumLearning.PaperWitness.Spectral.read`, `QuantumLearning.PaperWitness.Spectral.trace_two`, `QuantumLearning.PaperWitness.Spectral.physical`, `QuantumLearning.PaperWitness.Spectral.different`, `QuantumLearning.PaperWitness.Spectral.universal_input`

### D034 · Two calls on four rotations

**Lean** · Lines 777–808 · S11

Four real rotations of determinant one, a perfect general strategy and the exact ordered optimum. Two additional calculations use the same four rotations. An error-free ordered circuit with two calls must decline at least 1.44757% of the uniform inputs. An explicit measurement attains the exact bound. A third ordered call gives perfect identification with no rejected trials.

- `GateTetraSeparation.lean` · `QuantumLearning.GateTetra.rotation`, `QuantumLearning.GateTetra.sharp`, `QuantumLearning.GateTetra.separation`
- `GateTetraCircuit.lean` · `QuantumLearning.GateTetra.circuit_bound`
- `GateTetraOptimal.lean` · `QuantumLearning.GateTetra.attained`
- `PaperWitnessConstructions.lean` · `QuantumLearning.PaperWitness.Constructions.rotations`
- `PaperAuditHeraldCubes.lean` · `QuantumLearning.GateTetra.Herald.cube`, `QuantumLearning.GateTetra.Herald.first_norm`, `QuantumLearning.GateTetra.Herald.third_norm`, `QuantumLearning.GateTetra.Herald.mixed_cancel`
- `PaperAuditHeraldLaw.lean` · `QuantumLearning.GateTetra.Herald.Trial.law`, `QuantumLearning.GateTetra.Herald.Trial.errors_nonneg`, `QuantumLearning.GateTetra.Herald.count`
- `PaperAuditHeraldMixer.lean` · `QuantumLearning.GateTetra.Herald.direct_sq`, `QuantumLearning.GateTetra.Herald.rotated_sq`, `QuantumLearning.GateTetra.Herald.mixer`
- `PaperAuditHeraldCost.lean` · `QuantumLearning.GateTetra.Herald.Trial.sum_labels`, `QuantumLearning.GateTetra.Herald.Trial.sum_skip`, `QuantumLearning.GateTetra.Herald.Trial.cost`
- `PaperAuditHeraldFilter.lean` · `QuantumLearning.GateTetra.Herald.cross`, `QuantumLearning.GateTetra.Herald.gram_deficit`, `QuantumLearning.GateTetra.Herald.transfer`, `QuantumLearning.GateTetra.Herald.final_measurement`
- `PaperAuditHeraldRoute.lean` · `QuantumLearning.GateTetra.Herald.valid_oracle`, `QuantumLearning.GateTetra.Herald.traverse`, `QuantumLearning.GateTetra.Herald.interchange`, `QuantumLearning.GateTetra.Herald.experiment_eq`
- `PaperAuditHeraldCircuit.lean` · `QuantumLearning.GateTetra.Herald.physical`, `QuantumLearning.GateTetra.Herald.entry`, `QuantumLearning.GateTetra.Herald.each_skip`
- `PaperAuditHeraldOrthogonal.lean` · `QuantumLearning.GateTetra.Herald.term`, `QuantumLearning.GateTetra.Herald.distinguish`
- `PaperAuditHeraldTangent.lean` · `QuantumLearning.GateTetra.Herald.Trial.tangent`, `QuantumLearning.GateTetra.Herald.Trial.no_error`, `QuantumLearning.GateTetra.Herald.Trial.ceiling`
- `PaperAuditHeraldOptimum.lean` · `QuantumLearning.GateTetra.Herald.Trial.lower`, `QuantumLearning.GateTetra.Herald.trade`, `QuantumLearning.GateTetra.Herald.sharp_at_zero`, `QuantumLearning.GateTetra.Herald.frontier`
- `PaperAuditHeraldExact.lean` · `QuantumLearning.GateTetra.Herald.report_valid`, `QuantumLearning.GateTetra.Herald.noiseless`, `QuantumLearning.GateTetra.Herald.two_or_three`

### D035 · How often can I identify the entire list?

**Lean** · Lines 810–834 · S12

With two calls per device the general tester identifies almost the entire list while every sequential circuit has a vanishing probability of passing the same test. I then allow the circuit to allocate calls across devices. For one million independent uniform draws, at most 100 mistakes and independent unflagged replacements at five per million calls, the best sequential pass probability is below 0.01% at 2,000,000 calls and above 99.998% at 2,010,000 calls.

- `GateTetraRetrieval.lean` · `QuantumLearning.GateTetra.perfect_list`, `QuantumLearning.GateTetra.sharp_list`
- `GateTetraAccuracy.lean` · `QuantumLearning.GateTetra.crossing`, `QuantumLearning.GateTetra.ordinary_accuracy`, `QuantumLearning.GateTetra.joint_accuracy`
- `GateTetraMillion.lean` · `QuantumLearning.GateTetra.independent_faults`, `QuantumLearning.GateTetra.million`
- `GateTetraReaderPanel.lean` · `QuantumLearning.GateTetra.read_subset`, `QuantumLearning.GateTetra.read_list`, `QuantumLearning.GateTetra.physical_list_optimum`
- `GateTetraReaderTolerance.lean` · `QuantumLearning.GateTetra.diluted_valid`, `QuantumLearning.GateTetra.smaller_faults`
- `GateTetraReaderBounds.lean` · `QuantumLearning.GateTetra.recorded_threshold`, `QuantumLearning.GateTetra.variable_rates`
- `PaperWitnessRotations.lean` · `QuantumLearning.PaperWitness.Rotations.lists`, `QuantumLearning.PaperWitness.Rotations.positive_best`, `QuantumLearning.PaperWitness.Rotations.threshold`, `QuantumLearning.PaperWitness.Rotations.replacement_valid`, `QuantumLearning.PaperWitness.Rotations.fault`, `QuantumLearning.PaperWitness.Rotations.competitor`, `QuantumLearning.PaperWitness.Rotations.million_calls`
- `PaperAuditRotationBounds.lean` · `QuantumLearning.PaperAudit.Rotations.pass_nonneg`, `QuantumLearning.PaperAudit.Rotations.pass_le`
- `PaperAuditRotationLimits.lean` · `QuantumLearning.PaperAudit.Rotations.limits`
- `PaperAuditRotationCircuit.lean` · `QuantumLearning.PaperAudit.Rotations.channel`, `QuantumLearning.PaperAudit.Rotations.whole_list`
- `PaperAuditRotationThreshold.lean` · `QuantumLearning.PaperAudit.Rotations.strict_tail`, `QuantumLearning.PaperAudit.Rotations.first_test`, `QuantumLearning.PaperAudit.Rotations.second_test`
- `PaperAuditRotationLengths.lean` · `QuantumLearning.PaperAudit.Rotations.div_large`, `QuantumLearning.PaperAudit.Rotations.all_lengths`
- `PaperAuditRotationEvery.lean` · `QuantumLearning.PaperAudit.Rotations.every_list`, `QuantumLearning.PaperAudit.Rotations.percent`
- `PaperAuditQuotaInspect.lean` · `QuantumLearning.PaperAudit.Quota.tickets`, `QuantumLearning.PaperAudit.Quota.inspect`
- `PaperAuditQuotaSample.lean` · `QuantumLearning.PaperAudit.Quota.spot_power`, `QuantumLearning.PaperAudit.Quota.spot_bound`, `QuantumLearning.PaperAudit.Quota.spot_reader`, `QuantumLearning.PaperAudit.Quota.every_frequency`
- `PaperAuditMExponentRotations.lean` · `QuantumLearning.PaperAudit.Quota.sequential_subset`, `QuantumLearning.PaperAudit.Quota.sequential_zero`, `QuantumLearning.PaperAudit.Quota.rotations_exponent`, `QuantumLearning.PaperAudit.Quota.reader_exponent`, `QuantumLearning.PaperAudit.Quota.sequential_exponent`, `QuantumLearning.PaperAudit.Quota.tester_exponent`
- `PaperAuditProcessAll.lean` · `QuantumLearning.ProcessReading.universal`
- `PaperAuditProcessExponent.lean` · `QuantumLearning.ProcessReading.exponents`
- `PaperAuditProcessGap.lean` · `QuantumLearning.ProcessReading.score_nonneg`, `QuantumLearning.ProcessReading.above`, `QuantumLearning.ProcessReading.below`, `QuantumLearning.ProcessReading.amplify`
- `PaperAuditPooledProjection.lean` · `QuantumLearning.GateTetra.Pooled.Projector.price_psd`, `QuantumLearning.GateTetra.Pooled.Projector.product`, `QuantumLearning.GateTetra.Pooled.sandwich`
- `PaperAuditPooledCompare.lean` · `QuantumLearning.GateTetra.Pooled.rank_bound`, `QuantumLearning.GateTetra.Pooled.compare`
- `PaperAuditPooledConstants.lean` · `QuantumLearning.GateTetra.Pooled.stage`, `QuantumLearning.GateTetra.Pooled.query_check`, `QuantumLearning.GateTetra.Pooled.read_check`, `QuantumLearning.GateTetra.Pooled.charge_check`
- `PaperAuditPooledMetric.lean` · `QuantumLearning.GateTetra.Pooled.charge_bounds`, `QuantumLearning.GateTetra.Pooled.next_charge`, `QuantumLearning.GateTetra.Pooled.final_charge`
- `PaperAuditPooledRead.lean` · `QuantumLearning.GateTetra.Pooled.flat`, `QuantumLearning.GateTetra.Pooled.overlap_point`, `QuantumLearning.GateTetra.Pooled.read`, `QuantumLearning.GateTetra.Pooled.read_psd`, `QuantumLearning.GateTetra.Pooled.read_apply`
- `PaperAuditPooledControlled.lean` · `QuantumLearning.GateTetra.Pooled.propagate`, `QuantumLearning.GateTetra.Pooled.pull_entry`, `QuantumLearning.GateTetra.Pooled.isometry`
- `PaperAuditPooledCall.lean` · `QuantumLearning.GateTetra.Pooled.mean`, `QuantumLearning.GateTetra.Pooled.compression`, `QuantumLearning.GateTetra.Pooled.one_call`
- `PaperAuditPooledTable.lean` · `QuantumLearning.GateTetra.Pooled.ledger_psd`, `QuantumLearning.GateTetra.Pooled.tally_le`, `QuantumLearning.GateTetra.Pooled.rest_psd`, `QuantumLearning.GateTetra.Pooled.now`, `QuantumLearning.GateTetra.Pooled.later`
- `PaperAuditPooledAddress.lean` · `QuantumLearning.GateTetra.Pooled.expand_pos`, `QuantumLearning.GateTetra.Pooled.expand_pull`, `QuantumLearning.GateTetra.Pooled.at_address`
- `PaperAuditPooledFault.lean` · `QuantumLearning.GateTetra.Pooled.before`, `QuantumLearning.GateTetra.Pooled.after`, `QuantumLearning.GateTetra.Pooled.same_value`
- `PaperAuditPooledReduced.lean` · `QuantumLearning.GateTetra.Pooled.rp_order`, `QuantumLearning.GateTetra.Pooled.reduction`, `QuantumLearning.GateTetra.Pooled.pairing`, `QuantumLearning.GateTetra.Pooled.unchanged`
- `PaperAuditPooledPotential.lean` · `QuantumLearning.GateTetra.Pooled.good`, `QuantumLearning.GateTetra.Pooled.corrupted`, `QuantumLearning.GateTetra.Pooled.charge_mixture`, `QuantumLearning.GateTetra.Pooled.combined`
- `PaperAuditPooledScore.lean` · `QuantumLearning.GateTetra.Pooled.diagonal_entry`, `QuantumLearning.GateTetra.Pooled.paid`, `QuantumLearning.GateTetra.Pooled.terminal_bound`
- `PaperAuditPooledTree.lean` · `QuantumLearning.GateTetra.Pooled.average_sum`, `QuantumLearning.GateTetra.Pooled.average_mix`, `QuantumLearning.GateTetra.Pooled.bank_sum`, `QuantumLearning.GateTetra.Pooled.Tree.nonnegative`
- `PaperAuditPooledDepth.lean` · `QuantumLearning.GateTetra.Pooled.update`, `QuantumLearning.GateTetra.Pooled.Tree.pays`
- `PaperAuditPooledBudget.lean` · `QuantumLearning.GateTetra.Pooled.start_entry`, `QuantumLearning.GateTetra.Pooled.initial`, `QuantumLearning.GateTetra.Pooled.power`, `QuantumLearning.GateTetra.Pooled.pooled`
- `PaperAuditPooledExponential.lean` · `QuantumLearning.GateTetra.Pooled.scale`, `QuantumLearning.GateTetra.Pooled.headroom`, `QuantumLearning.GateTetra.Pooled.grouped`
- `PaperAuditPooledMillion.lean` · `QuantumLearning.GateTetra.Pooled.shared`, `QuantumLearning.GateTetra.Pooled.extra`, `QuantumLearning.GateTetra.Pooled.more`, `QuantumLearning.GateTetra.Pooled.million_devices`
- `PaperAuditPooledState.lean` · `QuantumLearning.GateTetra.Pooled.gram_reduce`, `QuantumLearning.GateTetra.Pooled.rows_apply`, `QuantumLearning.GateTetra.Pooled.physical_call`
- `PaperAuditPooledInstrument.lean` · `QuantumLearning.GateTetra.Pooled.split_gram`, `QuantumLearning.GateTetra.Pooled.label_only`
- `PaperAuditPooledLaboratory.lean` · `QuantumLearning.GateTetra.Pooled.born`, `QuantumLearning.GateTetra.Pooled.recorded`
- `PaperAuditPooledRun.lean` · `QuantumLearning.GateTetra.Pooled.blank`, `QuantumLearning.GateTetra.Pooled.from_lab`, `QuantumLearning.GateTetra.Pooled.unrestricted`, `QuantumLearning.GateTetra.Pooled.accuracy`, `QuantumLearning.GateTetra.Pooled.finite_lab`
- `PaperAuditPooledNormalization.lean` · `QuantumLearning.GateTetra.Pooled.clean_diag`, `QuantumLearning.GateTetra.Pooled.Tree.mass`, `QuantumLearning.GateTetra.Pooled.probabilities`
- `PaperAuditPooledSeparation.lean` · `QuantumLearning.GateTetra.Pooled.million_shared`, `QuantumLearning.GateTetra.Pooled.limits`
- `RetryGeometry.lean` · `QuantumLearning.GateTetra.Retry.third_call`, `QuantumLearning.GateTetra.Retry.gram_post`, `QuantumLearning.GateTetra.Retry.gram_retained`
- `RetryWeights.lean` · `QuantumLearning.GateTetra.Retry.x_exact`, `QuantumLearning.GateTetra.Retry.y_bounds`, `QuantumLearning.GateTetra.Retry.rate_split`, `QuantumLearning.GateTetra.Retry.robust186`
- `RetryDecode.lean` · `QuantumLearning.GateTetra.Retry.decode_post`, `QuantumLearning.GateTetra.Retry.proj_star`, `QuantumLearning.GateTetra.Retry.proj_sq`
- `RetryInstrument.lean` · `QuantumLearning.GateTetra.Retry.complete`, `QuantumLearning.GateTetra.Retry.on_guess`, `QuantumLearning.GateTetra.Retry.on_again`, `QuantumLearning.GateTetra.Retry.on_rest`
- `RetryReadout.lean` · `QuantumLearning.GateTetra.Retry.readout_complete`, `QuantumLearning.GateTetra.Retry.retry_readout`, `QuantumLearning.GateTetra.Retry.first_law`, `QuantumLearning.GateTetra.Retry.third_law`, `QuantumLearning.GateTetra.Retry.retry_prob`, `QuantumLearning.GateTetra.Retry.error_prob`
- `RetryFaults.lean` · `QuantumLearning.GateTetra.Retry.clean_born`, `QuantumLearning.GateTetra.Retry.device_bounds`, `QuantumLearning.GateTetra.Retry.per_device`
- `RetryKets.lean` · `QuantumLearning.GateTetra.Retry.weight_inst`, `QuantumLearning.GateTetra.Retry.tick_valid`, `QuantumLearning.GateTetra.Retry.seed_pure`, `QuantumLearning.GateTetra.Retry.reset_valid`, `QuantumLearning.GateTetra.Retry.reset_acts`
- `RetryCircuit.lean` · `QuantumLearning.GateTetra.Retry.Circuit.fits_bind`, `QuantumLearning.GateTetra.Retry.Circuit.val_const`, `QuantumLearning.GateTetra.Retry.Circuit.val_bind`, `QuantumLearning.GateTetra.Retry.Circuit.val_mono`
- `RetryDamage.lean` · `QuantumLearning.GateTetra.Retry.Circuit.val_range`, `QuantumLearning.GateTetra.Retry.Circuit.damage`, `QuantumLearning.GateTetra.Retry.noise_price`
- `RetryTransfer.lean` · `QuantumLearning.GateTetra.Retry.transposed`, `QuantumLearning.GateTetra.Retry.stack_iso`, `QuantumLearning.GateTetra.Retry.take_valid`, `QuantumLearning.GateTetra.Retry.substituted`
- `RetryCompile.lean` · `QuantumLearning.GateTetra.Retry.compile`
- `RetryPrior.lean` · `QuantumLearning.GateTetra.Retry.implement`, `QuantumLearning.GateTetra.Retry.implement_above`, `QuantumLearning.GateTetra.Retry.implement_atLeast`
- `RetryOperators.lean` · `QuantumLearning.GateTetra.Retry.second_vector`, `QuantumLearning.GateTetra.Retry.third_vector`, `QuantumLearning.GateTetra.Retry.row_prob`, `QuantumLearning.GateTetra.Retry.end_complete`, `QuantumLearning.GateTetra.Retry.split_complete`
- `RetryProbe.lean` · `QuantumLearning.GateTetra.Retry.probe_budget`, `QuantumLearning.GateTetra.Retry.probe_fits`, `QuantumLearning.GateTetra.Retry.probe_zero`
- `RetryIdeal.lean` · `QuantumLearning.GateTetra.Retry.late_value`, `QuantumLearning.GateTetra.Retry.clean_miss`, `QuantumLearning.GateTetra.Retry.clean_retry`
- `RetryObserved.lean` · `QuantumLearning.GateTetra.Retry.bins_eval`, `QuantumLearning.GateTetra.Retry.trial_miss`, `QuantumLearning.GateTetra.Retry.trial_use`
- `RetrySingle.lean` · `QuantumLearning.GateTetra.Retry.single_error`, `QuantumLearning.GateTetra.Retry.single_retry`, `QuantumLearning.GateTetra.Retry.all_limit`, `QuantumLearning.GateTetra.Retry.cost242`, `QuantumLearning.GateTetra.Retry.cost186`
- `RetryChannel.lean` · `QuantumLearning.GateTetra.Retry.represents`, `QuantumLearning.GateTetra.Retry.kraus_sum`, `QuantumLearning.GateTetra.Retry.onFirst_valid`, `QuantumLearning.GateTetra.Retry.rate_noise`
- `RetryReserve.lean` · `QuantumLearning.GateTetra.Retry.robust242`, `QuantumLearning.GateTetra.Retry.half_percent`
- `RetryCount.lean` · `QuantumLearning.GateTetra.Retry.count_mono`, `QuantumLearning.GateTetra.Retry.success_unit`, `QuantumLearning.GateTetra.Retry.enforce`
- `RetryTails.lean` · `QuantumLearning.GateTetra.Retry.error_moment`, `QuantumLearning.GateTetra.Retry.retry_moment`, `QuantumLearning.GateTetra.Retry.two_tails`
- `RetryPowers.lean` · `QuantumLearning.GateTetra.Retry.error242`, `QuantumLearning.GateTetra.Retry.extra242`, `QuantumLearning.GateTetra.Retry.error186`, `QuantumLearning.GateTetra.Retry.extra186`, `QuantumLearning.GateTetra.Retry.two_numbers`
- `RetryMillion.lean` · `QuantumLearning.GateTetra.Retry.half_blocks`, `QuantumLearning.GateTetra.Retry.million_pass`, `QuantumLearning.GateTetra.Retry.reserve_cost`
- `RetryAsymptotic.lean` · `QuantumLearning.GateTetra.Retry.tail_scale`, `QuantumLearning.GateTetra.Retry.extra_cost`, `QuantumLearning.GateTetra.Retry.three_per_thousand`, `QuantumLearning.GateTetra.Retry.success_limit`
- `RetryList.lean` · `QuantumLearning.GateTetra.Retry.visit_fits`, `QuantumLearning.GateTetra.Retry.read_fits`, `QuantumLearning.GateTetra.Retry.add_error`, `QuantumLearning.GateTetra.Retry.final_errors`
- `RetryCredit.lean` · `QuantumLearning.GateTetra.Retry.credit_step`, `QuantumLearning.GateTetra.Retry.visit_credit`, `QuantumLearning.GateTetra.Retry.read_credit`
- `RetryOperational.lean` · `QuantumLearning.GateTetra.Retry.program_bound`, `QuantumLearning.GateTetra.Retry.million_program`, `QuantumLearning.GateTetra.Retry.every_length`, `QuantumLearning.GateTetra.Retry.risk_vanishes`, `QuantumLearning.GateTetra.Retry.pass_unit`
- `RetryComparison.lean` · `QuantumLearning.GateTetra.Retry.million_witness`, `QuantumLearning.GateTetra.Retry.million_comparison`, `QuantumLearning.GateTetra.Retry.general_comparison`, `QuantumLearning.GateTetra.Retry.limit_one`, `QuantumLearning.GateTetra.Retry.limit_zero`
- `RetryMatched.lean` · `QuantumLearning.GateTetra.Retry.tester_million`, `QuantumLearning.GateTetra.Retry.matched_million`, `QuantumLearning.GateTetra.Retry.matched_limits`
- `BudgetInterval.lean` · `QuantumLearning.GateTetra.Retry.pass_normalized`, `QuantumLearning.GateTetra.Retry.sequential_interval`
- `EventPass.lean` · `QuantumLearning.GateTetra.Retry.Tests.nonempty`, `QuantumLearning.GateTetra.Retry.Tests.range`, `QuantumLearning.GateTetra.Retry.Tests.le_best`, `QuantumLearning.GateTetra.Retry.Tests.best_le`, `QuantumLearning.GateTetra.Retry.Tests.monotone`, `QuantumLearning.GateTetra.Retry.Tests.unit`, `QuantumLearning.GateTetra.Retry.program_class_tests`, `QuantumLearning.GateTetra.Retry.pooled_tests`
- `EventMillion.lean` · `QuantumLearning.GateTetra.Retry.Tests.positive`, `QuantumLearning.GateTetra.Retry.Tests.low`, `QuantumLearning.GateTetra.Retry.Tests.middle`, `QuantumLearning.GateTetra.Retry.Tests.high`, `QuantumLearning.GateTetra.Retry.Tests.million`
- `EventCompare.lean` · `QuantumLearning.GateTetra.Retry.best_pass_comparison`, `QuantumLearning.GateTetra.Retry.flag_comparison`, `QuantumLearning.GateTetra.Retry.fixed_program_ratio`

### D036 · How many orders do three calls require?

**Lean** · Lines 836–865 · S13

First slot freely specified and two coherent routes for three phase calls. The numerical separation is for the identical visibility example.

- `OrderUniversal.lean` · `Phase.ThreeCalls.universal_two`
- `OrderHeterogeneous.lean` · `Phase.ThreeCalls.heterogeneous`
- `OrderMinimum.lean` · `Phase.ThreeCalls.minimum_orders`
- `OrderAllThree.lean` · `Phase.ThreeCalls.full_three_calls`
- `OrderSix.lean` · `Phase.ThreeCalls.separated`
- `PaperWitnessOrders.lean` · `QuantumLearning.PaperWitness.Orders.full_score`, `QuantumLearning.PaperWitness.Orders.two_order_test`

### D037 · How long must the qubit remember?

**Lean** · Lines 867–884 · S14

A finite menu of duration lists with a common budget, a quantum archive in the comparison and classical carry in the fixed design.

- `ResetBridgeSandwich.lean` · `QuantumLearning.Reset.schedule_sandwich`
- `ResetBridgePhysical.lean` · `QuantumLearning.Reset.physical_reset`
- `ResetBridgeLocalList.lean` · `QuantumLearning.Reset.Precision.Surface.reset_ten`
- `ResetBridgeLocalArchive.lean` · `QuantumLearning.Reset.Precision.upper`
- `PaperWitnessResetTest.lean` · `QuantumLearning.PaperWitness.ResetTest.center`, `QuantumLearning.PaperWitness.ResetTest.difference`, `QuantumLearning.PaperWitness.ResetTest.moments`, `QuantumLearning.PaperWitness.ResetTest.effect_mass`, `QuantumLearning.PaperWitness.ResetTest.normalization`, `QuantumLearning.PaperWitness.ResetTest.legal_report`, `QuantumLearning.PaperWitness.ResetTest.trial`, `QuantumLearning.PaperWitness.ResetTest.cap_witness`, `QuantumLearning.PaperWitness.ResetTest.live_report`, `QuantumLearning.PaperWitness.ResetTest.physical_gain`, `QuantumLearning.PaperWitness.ResetTest.reset_gain`, `QuantumLearning.PaperWitness.ResetTest.surface`, `QuantumLearning.PaperWitness.ResetTest.design_gain`, `QuantumLearning.PaperWitness.ResetTest.local_gain`

### D038 · Two ways of finding a fault

**Lean** · Lines 886–907

Capped second moments and bounded reports give the two measures of contrast and a joint upper bound.

- `ResetBridgeReports.lean` · `QuantumLearning.Reset.cap_program`
- `ResetBridgeBudget.lean` · `QuantumLearning.Reset.polar_decomposition`
- `ResetBridgeSplit.lean` · `QuantumLearning.Reset.finite_split`
- `ResetBridgeUpper.lean` · `QuantumLearning.Reset.archive_upper`
- `ResetBridgeComparison.lean` · `QuantumLearning.Reset.reset_comparison`

### D039 · Measuring one quantity in the presence of others

**Lean** · Lines 909–918 · S15

The mixture realizes the prescribed derivative with scalar overhead ten or vector overhead ten times the rank. For the different setting of independent processes and a menu of sequences, the accompanying result gives 9r with r the rank of the prescribed mean derivative. One finite lottery matches all derivatives. This extension makes no claim of 9r through the resets of the stated corollary.

- `ResetBridgeNuisance.lean` · `QuantumLearning.Reset.Precision.prescribed_scalar`
- `ResetBridgeDirections.lean` · `QuantumLearning.Reset.Precision.prescribed_vector`
- `StopBridgeNuisance.lean` · `QuantumLearning.StopBridge.Layout.attaining_design`
- `PaperWitnessNuisance.lean` · `QuantumLearning.PaperWitness.Nuisance.allowed`, `QuantumLearning.PaperWitness.Nuisance.actual`, `QuantumLearning.PaperWitness.Nuisance.derivative`, `QuantumLearning.PaperWitness.Nuisance.works`, `QuantumLearning.PaperWitness.Nuisance.law_near`, `QuantumLearning.PaperWitness.Nuisance.expect`, `QuantumLearning.PaperWitness.Nuisance.calibration`, `QuantumLearning.PaperWitness.Nuisance.mean_value`, `QuantumLearning.PaperWitness.Nuisance.covariance_value`, `QuantumLearning.PaperWitness.Nuisance.joint`, `QuantumLearning.PaperWitness.Nuisance.rank_one`, `QuantumLearning.PaperWitness.Nuisance.scalar_response`, `QuantumLearning.PaperWitness.Nuisance.vector_response`
- `PaperAuditJointInterior.lean` · `QuantumLearning.Several.center_mem`, `QuantumLearning.Several.contract`, `QuantumLearning.Several.symmetric_hull`
- `PaperAuditJointMargin.lean` · `QuantumLearning.Several.sharper_bound`, `QuantumLearning.Several.strict_control`, `QuantumLearning.Several.strict_limit`
- `PaperAuditJointInformation.lean` · `QuantumLearning.Several.fisher_cap`, `QuantumLearning.Several.information_cap`
- `PaperAuditJointMoment.lean` · `QuantumLearning.Several.neg_moments`, `QuantumLearning.Several.symmetric`, `QuantumLearning.Several.barycenter`, `QuantumLearning.Several.separating_limit`
- `PaperAuditJointStrict.lean` · `QuantumLearning.Several.finite_program`, `QuantumLearning.Several.simulate`
- `PaperAuditJointResponse.lean` · `QuantumLearning.Several.response`, `QuantumLearning.Several.differentiated`, `QuantumLearning.Several.sample`
- `PaperAuditJointSupport.lean` · `QuantumLearning.Several.response_bound`, `QuantumLearning.Several.supports_law`
- `PaperAuditJointCompetitor.lean` · `QuantumLearning.Several.regular`, `QuantumLearning.Several.bounded`
- `PaperAuditJointPrepared.lean` · `QuantumLearning.Several.earned_response`
- `PaperAuditJointScalar.lean` · `QuantumLearning.Several.support`, `QuantumLearning.Several.simultaneous`, `QuantumLearning.Several.scalar`
- `PaperAuditJointVector.lean` · `QuantumLearning.Several.vector`
- `PaperAuditJointApparatus.lean` · `QuantumLearning.Several.apparatus`
- `PaperAuditJointImplementation.lean` · `QuantumLearning.Several.built`, `QuantumLearning.Several.implemented`
- `PaperAuditJointCovariance.lean` · `QuantumLearning.Several.covariance`

### D040 · The cost of a shorter lifetime

**Lean** · Lines 920–929

The coherent sum of squared durations gives both factors. Clock gates show the two obstructions. The clock example with one call per block shows that no positive fraction works at every length. At a million calls its coherence advantage is one, while the upper bound with resets is below 0.001571. The two Fisher information values are a trillion and a million.

- `ResetBridgeInformationPrice.lean` · `QuantumLearning.Reset.Precision.hardware_info`
- `ResetBridgeContrastPrice.lean` · `QuantumLearning.Reset.Precision.hardware_contrast`
- `ResetBridgeDirections.lean` · `QuantumLearning.Reset.Precision.prescribed_hardware`
- `ResetBridgeClockReadout.lean` · `QuantumLearning.Reset.Precision.Clock.information_obstruction`
- `ResetBridgeClockObstruction.lean` · `QuantumLearning.Reset.Precision.Clock.sharp_limits`
- `PaperAuditMemoryCuts.lean` · `QuantumLearning.Reset.Precision.Clock.singles_schedule`, `QuantumLearning.Reset.Precision.Clock.singles_weight`, `QuantumLearning.Reset.Precision.Clock.information_cut`, `QuantumLearning.Reset.Precision.Clock.contrast_cut`
- `PaperAuditMemoryVanish.lean` · `QuantumLearning.Reset.Precision.Clock.no_positive_fraction`, `QuantumLearning.Reset.Precision.Clock.million_resets`

### D041 · Certifying a gate without knowing the fault

**Lean** · Lines 931–958 · S16

Known reference, both completeness conventions and the exceptional qubit regime.

- `StopBridgeObservationRates.lean` · `Phase.Certification.Integrated.Observations.channel_cost`, `Phase.Certification.Integrated.Observations.unitary_cost`, `Phase.Certification.Integrated.Observations.special_cost`
- `StopBridgeCountedOptimal.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Price.channel_cost`, `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Price.unitary_cost`, `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Price.special_cost`
- `CertFiniteImprovement.lean` · `Phase.Certification.Finite.arbitrary_noise`
- `PaperWitnessCertification.lean` · `QuantumLearning.PaperWitness.Certification.forward`, `QuantumLearning.PaperWitness.Certification.actual_costs`

### D042 · Which part is new?

**Context** · Lines 960–961

The comparison to other query models and earlier bounds is bibliographic. The new costs here have the stated dependence on confidence and memory.

- `StopBridgeKnownLifetime.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.channels`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.unitaries`
- `StopBridgeCountedOptimal.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Price.channel_cost`

### D043 · A sum rule for confidence

**Lean** · Lines 963–980 · S17

The weighted integral applies to every balanced nonnegative integer array. The single-coordinate shifts have an equality witness.

- `StopBridgeSensitivity.lean` · `Phase.Certification.Integrated.joint_sensitivity`, `Phase.Certification.Integrated.joint_actual`
- `StopBridgeShiftSharp.lean` · `Phase.Certification.Integrated.Uniform.sharp`
- `PaperWitnessCertification.lean` · `QuantumLearning.PaperWitness.Certification.sum_rule`

### D044 · Proof following A sum rule for confidence

**Lean** · Lines 982–999

Analytic disk bound, boundary limit, sum rule and equality for the explicit shift experiment.

- `StopBridgePoissonJensen.lean` · `Phase.Certification.Integrated.jensen`, `Phase.Certification.Integrated.root_free`
- `StopBridgeArcLimit.lean` · `Phase.Certification.Integrated.radial_limit`, `Phase.Certification.Integrated.weighted_fatou`
- `StopBridgeArcFatou.lean` · `Phase.Certification.Integrated.weighted_upper`, `Phase.Certification.Integrated.weighted_lower`
- `StopBridgeArcSum.lean` · `Phase.Certification.Integrated.PolynomialRecord.integrated`
- `StopBridgeArcSchur.lean` · `Phase.Certification.Integrated.Schur.inequality`
- `StopBridgeSensitivity.lean` · `Phase.Certification.Integrated.joint_actual`
- `StopBridgeShift.lean` · `Phase.Certification.Integrated.Uniform.gate_affinity`
- `StopBridgeShiftSharp.lean` · `Phase.Certification.Integrated.Uniform.sharp`

### D045 · From a continuum to worst-case testing

**Lean** · Lines 1001–1009

Small arcs, disjoint cyclic neighbors with a third eigenvalue and the conversion from affinity to confidence.

- `StopBridgeArcRate.lean` · `Phase.Certification.Integrated.Arc.endpoint`, `Phase.Certification.Integrated.Arc.scale_lower`
- `StopBridgeCyclicDiamond.lean` · `Phase.Certification.Integrated.Probe.cyclic_diamond`
- `StopBridgeNoiseLimit.lean` · `Phase.Certification.Integrated.Noise.Limit.confidence`
- `StopBridgeObservationRates.lean` · `Phase.Certification.Integrated.Observations.unitary_cost`
- `PaperAuditQOverlap.lean` · `Phase.Certification.Integrated.perfect_overlap`, `Phase.Certification.Integrated.two_sided_overlap`, `Phase.Certification.Integrated.confidence.sharp_arc`

### D046 · How many levels, for how many calls?

**Lean** · Lines 1011–1047 · S18, S19

Costs for fixed and variable memory, worst-case acceptance at each hard budget and the unitary endpoints under the explicit controller conventions.

- `StopBridgeKnownLifetime.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.channels`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.unitaries`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.special`
- `StopBridgeKnownBudget.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.channel_rate`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.unitary_rate`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.short_rate`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.exact`
- `StopBridgeSliceMinimax.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Slice.all_promises`
- `StopBridgeCountedEvery.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Price.channel_rate`, `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Price.unitary_rate`
- `StopBridgeCountedEndpoints.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Price.sharp_all`, `Phase.Certification.Integrated.Cuts.Sequential.Instruments.Price.exact_all`
- `PaperWitnessCertification.lean` · `QuantumLearning.PaperWitness.Certification.lifetime`, `QuantumLearning.PaperWitness.Certification.finite_budget`, `QuantumLearning.PaperWitness.Certification.all_promises`

### D047 · A test that does not need to locate the error

**Lean** · Lines 1049–1063

The maximally entangled probe, the promise on the input and the repeated test.

- `CertFiniteImprovement.lean` · `Phase.Certification.Finite.arbitrary_noise`, `Phase.Certification.Finite.bell_promise`
- `CertFiniteTrials.lean` · `Phase.Certification.Finite.repeat_bound`

### D048 · Writing the error into a small register

**Lean** · Lines 1065–1077

The two branches, completion on the discarded subspace and the action of the resulting channel on the off-diagonal column.

- `CertFiniteDecoder.lean` · `Phase.Certification.Finite.decode_complete`, `Phase.Certification.Finite.decoder_off`
- `CertFiniteCoherence.lean` · `Phase.Certification.Finite.block_column`, `Phase.Certification.Finite.column_law`
- `CertFiniteDiscard.lean` · `Phase.Certification.Finite.complement_encode`
- `CertFiniteIterate.lean` · `Phase.Certification.Finite.output_column`

### D049 · Reading the error without learning its direction

**Lean** · Lines 1079–1096

Rejection probability, random probe, independent blocks and the endpoint for a one-call block.

- `CertFiniteIterate.lean` · `Phase.Certification.Finite.reject_formula`
- `CertFiniteLottery.lean` · `Phase.Certification.Finite.uniformity`
- `CertFiniteEvery.lean` · `Phase.Certification.Finite.every_budget`
- `CertFiniteLifetime.lean` · `Phase.Certification.Finite.lifetime_upper`

### D050 · Why an adaptive allocation cannot do better

**Lean** · Lines 1098–1110

Accumulation of distinguishability within and between blocks. The detailed estimates are in the certification appendix.

- `StopBridgeCutsYoung.lean` · `Phase.Certification.Integrated.Cuts.tree`
- `StopBridgeTreeEnergy.lean` · `Phase.Certification.Integrated.Cuts.Tree.energy`
- `StopBridgeLifetimeLower.lean` · `Phase.Certification.Integrated.Cuts.Stops.arbitrary`

### D051 · The local experiments of a unitary sensor

**Convention** · Lines 1112–1116

Setup for local equivalence with an external reference. The choice of operating point is an input.

- `StopBridgeSlotReference.lean` · `Phase.Radius.Slot.through`, `Phase.Radius.Slot.reference`, `Phase.Radius.Slot.simultaneous`
- `StopBridgeSlotEquivalence.lean` · `Phase.Radius.Slot.test_iff`, `Phase.Radius.Slot.memory_output`, `Phase.Radius.Slot.Experiment.as_test`

### D052 · A random position and a known inverse

**Lean** · Lines 1118–1134 · S20

Replacing a random slot, the derivative of the product with the inverse and equality on the reference extension. Memory size is handled separately.

- `StopBridgeSlotExperiment.lean` · `Phase.Radius.Slot.Experiment.literal`
- `StopBridgeSlotTangent.lean` · `Phase.Radius.Slot.cancellation`, `Phase.Radius.Slot.along`
- `StopBridgeSlotMatch.lean` · `Phase.Radius.Slot.derivative_eq`, `Phase.Radius.Slot.local_match`
- `StopBridgeSlotReference.lean` · `Phase.Radius.Slot.reference`, `Phase.Radius.Slot.simultaneous`
- `StopBridgeSlotEquivalence.lean` · `Phase.Radius.Slot.test_iff`
- `StopBridgeSlotClassical.lean` · `Phase.Radius.Slot.classical_slot`
- `PaperWitnessSlotsTest.lean` · `QuantumLearning.PaperWitness.SlotsTest.unitary`, `QuantumLearning.PaperWitness.SlotsTest.active_classical`, `QuantumLearning.PaperWitness.SlotsTest.effective_record`, `QuantumLearning.PaperWitness.SlotsTest.equivalent_test`

### D053 · Proof following A random position and a known inverse

**Lean** · Lines 1136–1142

Replacing a random slot, the derivative of the product with the inverse and equality on the reference extension. Memory size is handled separately.

- `StopBridgeSlotExperiment.lean` · `Phase.Radius.Slot.Experiment.literal`
- `StopBridgeSlotTangent.lean` · `Phase.Radius.Slot.cancellation`, `Phase.Radius.Slot.along`
- `StopBridgeSlotMatch.lean` · `Phase.Radius.Slot.derivative_eq`, `Phase.Radius.Slot.local_match`
- `StopBridgeSlotReference.lean` · `Phase.Radius.Slot.reference`, `Phase.Radius.Slot.simultaneous`
- `StopBridgeSlotEquivalence.lean` · `Phase.Radius.Slot.test_iff`
- `StopBridgeSlotClassical.lean` · `Phase.Radius.Slot.classical_slot`

### D054 · Which measurements and covariances are possible?

**Lean** · Lines 1144–1159 · S21

Both directions of the complex Gram condition, the readout and probability records including outcomes of nominal probability zero.

- `UnitaryPureRegion.lean` · `Phase.UnitaryMemory.jointReports_iff_feasible`
- `StopBridgeReplica.lean` · `Phase.UnitaryMemory.joint_record_iff`
- `StopBridgeCovariance.lean` · `Phase.UnitaryMemory.covariance_register_iff`
- `UnitaryPureRead.lean` · `Phase.UnitaryMemory.pure_readout`
- `PaperWitnessRegister.lean` · `QuantumLearning.PaperWitness.Register.rank_two`, `QuantumLearning.PaperWitness.Register.witness`, `QuantumLearning.PaperWitness.Register.feasible`, `QuantumLearning.PaperWitness.Register.full`, `QuantumLearning.PaperWitness.Register.estimated`, `QuantumLearning.PaperWitness.Register.price`, `QuantumLearning.PaperWitness.Register.compressed`, `QuantumLearning.PaperWitness.Register.loss`, `QuantumLearning.PaperWitness.Register.classical_loss`, `QuantumLearning.PaperWitness.Register.insufficient`, `QuantumLearning.PaperWitness.Register.sufficient`, `QuantumLearning.PaperWitness.Register.active`, `QuantumLearning.PaperWitness.Register.record_witness`, `QuantumLearning.PaperWitness.Register.indicator`

### D055 · Proof following Which measurements and covariances are possible?

**Lean** · Lines 1161–1172

Both directions of the complex Gram condition, the readout and probability records including outcomes of nominal probability zero.

- `UnitaryPureRegion.lean` · `Phase.UnitaryMemory.jointReports_iff_feasible`
- `StopBridgeReplica.lean` · `Phase.UnitaryMemory.joint_record_iff`
- `StopBridgeCovariance.lean` · `Phase.UnitaryMemory.covariance_register_iff`
- `UnitaryPureRead.lean` · `Phase.UnitaryMemory.pure_readout`

### D056 · Why keep the complex entries?

**Lean** · Lines 1174–1179

Individual and joint quadrature variances, imaginary parts, the attaining readout and the limiting ratio.

- `StopBridgeQuadratures.lean` · `Phase.UnitaryMemory.Quadratures.sensor`
- `StopBridgeQuadratureBasis.lean` · `Phase.UnitaryMemory.Quadratures.mode_gram`
- `StopBridgeQuadratureInput.lean` · `Phase.UnitaryMemory.Quadratures.overlap`
- `StopBridgeAxesLower.lean` · `Phase.UnitaryMemory.Quadratures.lower_joint`
- `StopBridgeAxesUpper.lean` · `Phase.UnitaryMemory.Quadratures.joint_optimum`
- `StopBridgeImaginary.lean` · `Phase.UnitaryMemory.Quadratures.discarded_imaginary`
- `StopBridgeAxisVariance.lean` · `Phase.UnitaryMemory.Quadratures.individual_minimum`
- `StopBridgeAxisGap.lean` · `Phase.UnitaryMemory.Quadratures.penalty_limit`

### D057 · Scheduling a measurement of one quantity

**Lean** · Lines 1181–1200 · S22

Directional upper bound, minimization over nuisance parameters and attainable scalar readout, including choice within a menu.

- `StopBridgeProfile.lean` · `QuantumLearning.StopBridge.Declared.Schedules.profile`
- `StopBridgeFlexible.lean` · `QuantumLearning.StopBridge.Declared.Schedules.menu_maximum`, `QuantumLearning.StopBridge.Declared.Schedules.menu_profile`
- `StopBridgeBranches.lean` · `QuantumLearning.StopBridge.Exclusive.ClassicalTimes.quantum`
- `StopBridgeSecantCompact.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.attain`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.profile`
- `StopBridgeSecantClosure.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.local_closure`
- `StopBridgeSecantInclusion.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Inclusion.program`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Inclusion.simulate`
- `StopBridgeSecantBroad.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.broad_maximum`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.broad_profile`
- `StopBridgeOrderedRealize.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Packet.Valid.realize`
- `StopBridgeOrderedCubature.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Fits.process`
- `StopBridgeOrderedClass.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.maximum`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.profile`
- `StopBridgeOrderedInsert.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.feed`
- `StopBridgeOrderedNormalize.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.adapt_valid`
- `StopBridgeOrderedGate.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Experiment.circuit`
- `StopBridgeOrderedReadout.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Experiment.raw`
- `StopBridgeFeedPlan.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.of_program`
- `StopBridgeFeedReduce.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.reduce`
- `StopBridgeFeedProfile.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.profile`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.attain`
- `StopBridgeFeedReadout.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.rawInside`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.rawOutside`
- `StopBridgeFeedCall.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.unitary`
- `PaperWitnessMenus.lean` · `QuantumLearning.PaperWitness.Menus.active`, `QuantumLearning.PaperWitness.Menus.calibrated`, `QuantumLearning.PaperWitness.Menus.optimum`

### D058 · Proof following Scheduling a measurement of one quantity

**Lean** · Lines 1202–1210

The directional upper bound allows a compact menu and recorded feedback within blocks. A mixture of at most p + 1 designs attains the precision when it is positive. Zero precision rules out the derivative.

- `StopBridgeProfile.lean` · `QuantumLearning.StopBridge.Declared.Schedules.profile`
- `StopBridgeFlexible.lean` · `QuantumLearning.StopBridge.Declared.Schedules.menu_maximum`, `QuantumLearning.StopBridge.Declared.Schedules.menu_profile`
- `StopBridgeBranches.lean` · `QuantumLearning.StopBridge.Exclusive.ClassicalTimes.quantum`
- `StopBridgeSecantCompact.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.attain`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.profile`
- `StopBridgeSecantClosure.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.local_closure`
- `StopBridgeSecantInclusion.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Inclusion.program`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Inclusion.simulate`
- `StopBridgeSecantBroad.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.broad_maximum`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.broad_profile`
- `StopBridgeOrderedRealize.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Packet.Valid.realize`
- `StopBridgeOrderedCubature.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Fits.process`
- `StopBridgeOrderedClass.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.maximum`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.profile`
- `StopBridgeOrderedInsert.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.feed`
- `StopBridgeOrderedNormalize.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.adapt_valid`
- `StopBridgeOrderedGate.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Experiment.circuit`
- `StopBridgeOrderedReadout.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Experiment.raw`
- `StopBridgeFeedPlan.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.of_program`
- `StopBridgeFeedReduce.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.reduce`
- `StopBridgeFeedProfile.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.profile`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.attain`
- `StopBridgeFeedReadout.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.rawInside`, `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.rawOutside`
- `StopBridgeFeedCall.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Secant.Menu.Ordered.Feed.Run.unitary`

### D059 · What can be gained by tossing one coin?

**Lean** · Lines 1212–1215

The two-block example compares the local risks of fixed and randomized choices.

- `StopBridgeCoin.lean` · `QuantumLearning.StopBridge.Coin.midpoint_minimum`
- `StopBridgeCoinRisk.lean` · `QuantumLearning.StopBridge.Coin.optimum`, `QuantumLearning.StopBridge.Coin.improvement`, `QuantumLearning.StopBridge.Coin.unbounded`
- `StopBridgeCoinReport.lean` · `QuantumLearning.StopBridge.Coin.fair_report`

### D060 · Which calibration would improve the estimate?

**Lean** · Lines 1217–1225

The null directions of the reference experiment, the combined information and the unrelated-reference case.

- `StopBridgeReference.lean` · `QuantumLearning.StopBridge.Reference.kernel_iff`
- `StopBridgeCalibration.lean` · `QuantumLearning.StopBridge.Reference.calibration`
- `StopBridgeSideExample.lean` · `QuantumLearning.StopBridge.SideExample.exact_risk`, `QuantumLearning.StopBridge.SideExample.unrelated_zero`

### D061 · The exact cost of a memory schedule

**Lean** · Lines 1227–1258 · S23

Schedule recursion, matching upper and lower bounds and the star sensor that attains the trace bound.

- `StopBridgeScheduledBound.lean` · `Phase.MemorySchedule.Observed.bound`, `Phase.MemorySchedule.Observed.variance`, `Phase.MemorySchedule.Observed.full_required`
- `StopBridgeStarMaximum.lean` · `Phase.MemorySchedule.star_maximum`
- `StopBridgeEmulation.lean` · `Phase.MemorySchedule.schedule_emulate`
- `StopBridgeSharp.lean` · `Phase.MemorySchedule.Star.least`, `Phase.MemorySchedule.Star.sharp`, `Phase.MemorySchedule.Star.necessary_cut`
- `StopBridgeCapacityBound.lean` · `Phase.MemorySchedule.Capacity.necessity`
- `StopBridgeCapacityEmulator.lean` · `Phase.MemorySchedule.Capacity.emulate`
- `StopBridgeCapacityMaximum.lean` · `Phase.MemorySchedule.Capacity.star_maximum`
- `StopBridgeCapacitySharp.lean` · `Phase.MemorySchedule.Capacity.least`, `Phase.MemorySchedule.Capacity.sharp`, `Phase.MemorySchedule.Capacity.necessary_cut`
- `StopBridgeCapacityUniversal.lean` · `Phase.MemorySchedule.Capacity.schedule`, `Phase.MemorySchedule.Capacity.no_loss`
- `PaperWitnessRegister.lean` · `QuantumLearning.PaperWitness.Register.rank_two`, `QuantumLearning.PaperWitness.Register.witness`, `QuantumLearning.PaperWitness.Register.feasible`, `QuantumLearning.PaperWitness.Register.full`, `QuantumLearning.PaperWitness.Register.estimated`, `QuantumLearning.PaperWitness.Register.price`, `QuantumLearning.PaperWitness.Register.compressed`, `QuantumLearning.PaperWitness.Register.loss`, `QuantumLearning.PaperWitness.Register.classical_loss`, `QuantumLearning.PaperWitness.Register.insufficient`, `QuantumLearning.PaperWitness.Register.sufficient`, `QuantumLearning.PaperWitness.Register.active`, `QuantumLearning.PaperWitness.Register.record_witness`, `QuantumLearning.PaperWitness.Register.indicator`

### D062 · Fixed memory

**Lean** · Lines 1260–1266

The constant-width recurrence, its limiting increment and the single-target guarantee.

- `VectorLaw.lean` · `Phase.VectorMemory.f_full`
- `VectorGrowth.lean` · `Phase.VectorMemory.limit_fraction`
- `StopBridgeFixedLoss.lean` · `Phase.MemorySchedule.one_qubit`, `Phase.MemorySchedule.fixed_limit`, `Phase.MemorySchedule.increment_limit`

### D063 · The order matters

**Lean** · Lines 1268–1286 · S24

Both schedules and the obstruction, the two rounded variance multipliers, the Fisher rank argument and necessity of each cut.

- `StopBridgeOrdering.lean` · `Phase.MemorySchedule.Four.obstruction`, `Phase.MemorySchedule.Four.forward`, `Phase.MemorySchedule.Four.backward`
- `PaperDetailRegister.lean` · `QuantumLearning.PaperDetail.memory_table`
- `StopBridgeFisher.lean` · `Phase.UnitaryMemory.Matches.fisher_rank`, `Phase.UnitaryMemory.Matches.fixed_draw`, `Phase.UnitaryMemory.reproduce_fisher`
- `StopBridgeCovariance.lean` · `Phase.UnitaryMemory.covariance_register_iff`
- `StopBridgeSharp.lean` · `Phase.MemorySchedule.Star.necessary_cut`
- `StopBridgeCapacityRecord.lean` · `Phase.MemorySchedule.Capacity.reproduce_physical`
- `StopBridgeCapacityNoLabels.lean` · `Phase.MemorySchedule.Capacity.LocalRecord.information`, `Phase.MemorySchedule.Capacity.record`
- `StopBridgeCapacityThreshold.lean` · `Phase.MemorySchedule.Capacity.threshold`, `Phase.MemorySchedule.Capacity.covariance_threshold`
- `StopBridgeCapacityEstimates.lean` · `Phase.MemorySchedule.Capacity.estimate_iff`, `Phase.MemorySchedule.Capacity.covariance`
- `PaperWitnessRegister.lean` · `QuantumLearning.PaperWitness.Register.rank_two`, `QuantumLearning.PaperWitness.Register.witness`, `QuantumLearning.PaperWitness.Register.feasible`, `QuantumLearning.PaperWitness.Register.full`, `QuantumLearning.PaperWitness.Register.estimated`, `QuantumLearning.PaperWitness.Register.price`, `QuantumLearning.PaperWitness.Register.compressed`, `QuantumLearning.PaperWitness.Register.loss`, `QuantumLearning.PaperWitness.Register.classical_loss`, `QuantumLearning.PaperWitness.Register.insufficient`, `QuantumLearning.PaperWitness.Register.sufficient`, `QuantumLearning.PaperWitness.Register.active`, `QuantumLearning.PaperWitness.Register.record_witness`, `QuantumLearning.PaperWitness.Register.indicator`

### D064 · How the register is used

**Lean** · Lines 1288–1300

Subset distribution, Kraus completeness, conditional derivatives, symmetrization and final readout.

- `StopBridgeShuffle.lean` · `Phase.MemorySchedule.Cutoff.subsets`, `Phase.MemorySchedule.Counter.lottery`
- `StopBridgeFilterBank.lean` · `Phase.MemorySchedule.Lottery.complete`, `Phase.MemorySchedule.Lottery.vacuum`, `Phase.MemorySchedule.Lottery.active`
- `StopBridgeMeasurement.lean` · `Phase.MemorySchedule.wave_exists`
- `StopBridgeLedgerUpdate.lean` · `Phase.MemorySchedule.Ledger.amp_second`, `Phase.MemorySchedule.Ledger.extend`
- `StopBridgeArrangement.lean` · `Phase.MemorySchedule.arrangement`
- `StopBridgeSurvive.lean` · `Phase.MemorySchedule.restore`

### D065 · When should the large register be available?

**Lean** · Lines 1302–1316 · S25

Exchange of stretches, best placement of larger registers and the asymptotic gains for the specified schedules.

- `StopBridgeStretch.lean` · `Phase.MemorySchedule.Timing.stretch_lower`
- `StopBridgeStretchConvex.lean` · `Phase.MemorySchedule.Timing.stretch_mix`
- `StopBridgeCompressRuns.lean` · `Phase.MemorySchedule.Timing.pack`
- `StopBridgePlacement.lean` · `Phase.MemorySchedule.Timing.first_best`, `Phase.MemorySchedule.Timing.placement`
- `StopBridgeRunLimit.lean` · `Phase.MemorySchedule.Timing.fraction_map`
- `StopBridgeFirstLimit.lean` · `Phase.MemorySchedule.Timing.half_limit`
- `StopBridgeAny.lean` · `Phase.MemorySchedule.any`, `Phase.MemorySchedule.normalized_upper`, `Phase.MemorySchedule.decreasing_limit`
- `PaperFigureRuns.lean` · `Phase.MemorySchedule.Timing.Figure.runs_mem`, `Phase.MemorySchedule.Timing.Figure.runs_nodup`, `Phase.MemorySchedule.Timing.Figure.runs_nonempty`, `Phase.MemorySchedule.Timing.Figure.calls_of_runs`
- `PaperFigurePatterns.lean` · `Phase.MemorySchedule.Timing.Figure.prefix_order`, `Phase.MemorySchedule.Timing.Figure.cuts_injective`, `Phase.MemorySchedule.Timing.Figure.cuts_inventory`, `Phase.MemorySchedule.Timing.Figure.exact_schedules`, `Phase.MemorySchedule.Timing.Figure.unique_schedules`
- `PaperFigureHistogram.lean` · `Phase.MemorySchedule.Timing.Figure.plot_histogram`, `Phase.MemorySchedule.Timing.Figure.bin_interval`, `Phase.MemorySchedule.Timing.Figure.value_nonnegative`, `Phase.MemorySchedule.Timing.Figure.histogramBin_eq`, `Phase.MemorySchedule.Timing.Figure.figure_three_a`
- `PaperFigureMedian.lean` · `Phase.MemorySchedule.Timing.Figure.sample_test`, `Phase.MemorySchedule.Timing.Figure.middle_values`, `Phase.MemorySchedule.Timing.Figure.rounded_median`, `Phase.MemorySchedule.Timing.Figure.median_figure`
- `PaperFigureBest.lean` · `Phase.MemorySchedule.Timing.Figure.last_is_best`, `Phase.MemorySchedule.Timing.Figure.rounded_best`, `Phase.MemorySchedule.Timing.Figure.best_figure`
- `PaperWitnessPlacement.lean` · `QuantumLearning.PaperWitness.Placement.optimum`, `QuantumLearning.PaperWitness.Placement.alternating_limit`

### D066 · Proof following When should the large register be available?

**Lean** · Lines 1318–1343

Exchange of stretches, best placement of larger registers and the asymptotic gains for the specified schedules.

- `StopBridgeStretch.lean` · `Phase.MemorySchedule.Timing.stretch_lower`
- `StopBridgeStretchConvex.lean` · `Phase.MemorySchedule.Timing.stretch_mix`
- `StopBridgeCompressRuns.lean` · `Phase.MemorySchedule.Timing.pack`
- `StopBridgePlacement.lean` · `Phase.MemorySchedule.Timing.first_best`, `Phase.MemorySchedule.Timing.placement`
- `StopBridgeRunLimit.lean` · `Phase.MemorySchedule.Timing.fraction_map`
- `StopBridgeFirstLimit.lean` · `Phase.MemorySchedule.Timing.half_limit`
- `StopBridgeAny.lean` · `Phase.MemorySchedule.any`, `Phase.MemorySchedule.normalized_upper`, `Phase.MemorySchedule.decreasing_limit`

### D067 · Returning a quantum output

**Convention** · Lines 1345–1347

Convention for memory carried by the experiment and the untouched reference.

- `StopBridgeSlotEquivalence.lean` · `Phase.Radius.Slot.Experiment.as_test`

### D068 · A test for a requested operation

**Lean** · Lines 1349–1369 · S26

Completely positive requests, Gram feasibility, minimal isometry and the sufficiency of the stated register size.

- `StopBridgeStinespring.lean` · `Phase.Operations.requests_iff`
- `StopBridgeQuantumOutput.lean` · `Phase.Operations.operation_iff`, `Phase.Operations.operation_register`
- `ResetBridgeOutputProgram.lean` · `QuantumLearning.Reset.Output.gram`, `QuantumLearning.Reset.Output.test_sizes`
- `ResetBridgeOutputSequential.lean` · `QuantumLearning.Reset.Output.Sequential.joint`
- `ResetBridgeOutputRank.lean` · `QuantumLearning.Reset.Output.compression`, `QuantumLearning.Reset.Output.universal_levels`
- `ResetBridgeOutputPhysical.lean` · `QuantumLearning.Reset.Output.physical_gram`, `QuantumLearning.Reset.Output.minimal_design`
- `ResetBridgeOutputAdaptive.lean` · `QuantumLearning.Reset.Output.flexible_iff`, `QuantumLearning.Reset.Output.record_iff`
- `ResetBridgeOutputRawStage.lean` · `QuantumLearning.Reset.Output.Raw.recover_output`
- `PaperWitnessQuantumOutput.lean` · `QuantumLearning.PaperWitness.QuantumOutput.hermitian`, `QuantumLearning.PaperWitness.QuantumOutput.sensor`, `QuantumLearning.PaperWitness.QuantumOutput.active`, `QuantumLearning.PaperWitness.QuantumOutput.identity`, `QuantumLearning.PaperWitness.QuantumOutput.transforms`, `QuantumLearning.PaperWitness.QuantumOutput.realizes`, `QuantumLearning.PaperWitness.QuantumOutput.feasible`, `QuantumLearning.PaperWitness.QuantumOutput.register`, `QuantumLearning.PaperWitness.QuantumOutput.budget`, `QuantumLearning.PaperWitness.QuantumOutput.two_levels`, `QuantumLearning.PaperWitness.QuantumOutput.four_in_general`

### D069 · Proof of feasibility and the upper bound

**Lean** · Lines 1371–1381

Completely positive requests, Gram feasibility, minimal isometry and the sufficiency of the stated register size.

- `StopBridgeStinespring.lean` · `Phase.Operations.requests_iff`
- `StopBridgeQuantumOutput.lean` · `Phase.Operations.operation_iff`, `Phase.Operations.operation_register`
- `ResetBridgeOutputProgram.lean` · `QuantumLearning.Reset.Output.gram`, `QuantumLearning.Reset.Output.test_sizes`
- `ResetBridgeOutputSequential.lean` · `QuantumLearning.Reset.Output.Sequential.joint`
- `ResetBridgeOutputRank.lean` · `QuantumLearning.Reset.Output.compression`, `QuantumLearning.Reset.Output.universal_levels`
- `ResetBridgeOutputPhysical.lean` · `QuantumLearning.Reset.Output.physical_gram`, `QuantumLearning.Reset.Output.minimal_design`
- `ResetBridgeOutputAdaptive.lean` · `QuantumLearning.Reset.Output.flexible_iff`, `QuantumLearning.Reset.Output.record_iff`
- `ResetBridgeOutputRawStage.lean` · `QuantumLearning.Reset.Output.Raw.recover_output`

### D070 · Why every level can be necessary

**Lean** · Lines 1383–1384

Rank witness and cost of approximation. See the construction and stability estimates in the appendix.

- `StopBridgeEachCut.lean` · `Phase.EchoMemory.Probes.witness`
- `StopBridgeStable.lean` · `Phase.EchoMemory.Probes.stable_witness`
- `ResetBridgeOutputGatePhysical.lean` · `QuantumLearning.Reset.Output.gate_physical`
- `ResetBridgeOutputGateTest.lean` · `QuantumLearning.Reset.Output.gate_test`, `QuantumLearning.Reset.Output.gate_feedback`, `QuantumLearning.Reset.Output.gate_joint`, `QuantumLearning.Reset.Output.gate_least`
- `ResetBridgeOutputTransformations.lean` · `QuantumLearning.Reset.Output.transformations`

### D071 · A smaller register for unitary targets

**Lean** · Lines 1386–1392

The zero block row, the scalar in the generator and the memory needed for the nominal identity.

- `StopBridgeCenter.lean` · `Phase.Operations.Program.first_row`
- `StopBridgeCommutator.lean` · `Phase.Operations.commutator_iff`, `Phase.Operations.unitary_necessary`
- `StopBridgeTransformation.lean` · `Phase.Operations.Transforms.implementation`, `Phase.Operations.unitary_iff`
- `StopBridgeNominal.lean` · `Phase.Operations.nominal_cut`, `Phase.Operations.identity_register`
- `ResetBridgeOutputGatePhysical.lean` · `QuantumLearning.Reset.Output.gate_physical`
- `ResetBridgeOutputGateTest.lean` · `QuantumLearning.Reset.Output.gate_test`, `QuantumLearning.Reset.Output.gate_feedback`, `QuantumLearning.Reset.Output.gate_joint`, `QuantumLearning.Reset.Output.gate_least`
- `ResetBridgeOutputTransformations.lean` · `QuantumLearning.Reset.Output.transformations`

### D072 · How local is the replacement?

**Lean** · Lines 1394–1411 · S27

Uniform upper estimates and a joint lower example for output reuse.

- `StopBridgeRadius.lean` · `Phase.Radius.radius`
- `StopBridgeRadiusLimit.lean` · `Phase.Radius.state_vanishes`, `Phase.Radius.channel_vanishes`
- `StopBridgeReusable.lean` · `Phase.Radius.channel_upper`
- `StopBridgeTwoTasks.lean` · `Phase.Radius.common_lower`
- `ResetBridgeOutputReferences.lean` · `QuantumLearning.Reset.Output.distance_pure`, `QuantumLearning.Reset.Output.distance_refs`
- `ResetBridgeOutputAdaptiveDiamond.lean` · `QuantumLearning.Reset.Output.Adaptive.diamond`
- `ResetBridgeOutputAdaptiveRadius.lean` · `QuantumLearning.Reset.Output.adaptive_radius`
- `ResetBridgeOutputReusable.lean` · `QuantumLearning.Reset.Output.channel_design`, `QuantumLearning.Reset.Output.state_design`
- `ResetBridgeOutputRadius.lean` · `QuantumLearning.Reset.Output.comparisons`, `QuantumLearning.Reset.Output.vanishes`
- `ResetBridgeOutputFeedbackRadius.lean` · `QuantumLearning.Reset.Output.Flexible.channel_radius`, `QuantumLearning.Reset.Output.Flexible.state_radius`
- `PaperWitnessRadiusTest.lean` · `QuantumLearning.PaperWitness.RadiusTest.normalized_prep`, `QuantumLearning.PaperWitness.RadiusTest.normalized_spin`, `QuantumLearning.PaperWitness.RadiusTest.normalized_post`, `QuantumLearning.PaperWitness.RadiusTest.state_gap`, `QuantumLearning.PaperWitness.RadiusTest.channel_gap`, `QuantumLearning.PaperWitness.RadiusTest.upper`

### D073 · Deciding when to stop an experiment

**Lean** · Lines 1413–1443 · S28

The stopping recursion, achievable policies and the scalar information optimum for specified tail constraints.

- `StopBridgePrefix.lean` · `QuantumLearning.StopBridge.Prefix.measured_information`, `QuantumLearning.StopBridge.Prefix.quantum`
- `StopBridgePriceTree.lean` · `QuantumLearning.StopBridge.Prices.Tree.bellman`, `QuantumLearning.StopBridge.Prices.Tree.policy`
- `StopBridgeOptimal.lean` · `QuantumLearning.StopBridge.Layout.attain`, `QuantumLearning.StopBridge.Layout.optimal`
- `StopBridgeMeasuredComplete.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Extended.physical_iff`, `QuantumLearning.StopBridge.MeasurablePolicy.Extended.optimal`, `QuantumLearning.StopBridge.MeasurablePolicy.Extended.precision`, `QuantumLearning.StopBridge.MeasurablePolicy.Extended.attain`
- `StopBridgeTimelineLayout.lean` · `QuantumLearning.StopBridge.Timeline.same`, `QuantumLearning.StopBridge.Timeline.policy_eq`
- `StopBridgeTimelineReward.lean` · `QuantumLearning.StopBridge.Timeline.grouped`, `QuantumLearning.StopBridge.Timeline.evaluate`
- `StopBridgeTimelineValue.lean` · `QuantumLearning.StopBridge.Timeline.greatest`, `QuantumLearning.StopBridge.Timeline.install_value`, `QuantumLearning.StopBridge.Timeline.eq_of_agree`
- `StopBridgeTimelineEligibility.lean` · `QuantumLearning.StopBridge.Timeline.permitted`, `QuantumLearning.StopBridge.Timeline.installed`, `QuantumLearning.StopBridge.Timeline.terminal`
- `StopBridgeTimelineBellman.lean` · `QuantumLearning.StopBridge.Timeline.continuation`, `QuantumLearning.StopBridge.Timeline.bellman`, `QuantumLearning.StopBridge.Timeline.information`
- `StopBridgeTimelineHistory.lean` · `QuantumLearning.StopBridge.Timeline.eligible`, `QuantumLearning.StopBridge.Timeline.done`, `QuantumLearning.StopBridge.Timeline.at_history`
- `StopBridgeTimelinePath.lean` · `QuantumLearning.StopBridge.Timeline.route_after`, `QuantumLearning.StopBridge.Timeline.available`, `QuantumLearning.StopBridge.Timeline.priced`, `QuantumLearning.StopBridge.Timeline.durations`
- `StopBridgeTimelineSchedule.lean` · `QuantumLearning.StopBridge.Timeline.best`, `QuantumLearning.StopBridge.Timeline.preset_information`, `QuantumLearning.StopBridge.Timeline.profile`
- `StopBridgeTimelineAtom.lean` · `QuantumLearning.StopBridge.Timeline.point_weight`, `QuantumLearning.StopBridge.Timeline.point_signal`, `QuantumLearning.StopBridge.Timeline.point_value`, `QuantumLearning.StopBridge.Timeline.fixed_available`
- `StopBridgeTimelineBill.lean` · `QuantumLearning.StopBridge.Timeline.first`, `QuantumLearning.StopBridge.Timeline.completed`
- `StopBridgeTimelinePoint.lean` · `QuantumLearning.StopBridge.Timeline.point_charges`, `QuantumLearning.StopBridge.Timeline.prescribed_step`, `QuantumLearning.StopBridge.Timeline.prescribed_bellman`, `QuantumLearning.StopBridge.Timeline.PointBellman.eq_prescribed`
- `StopBridgeTimelineRecovery.lean` · `QuantumLearning.StopBridge.Timeline.point_cost`, `QuantumLearning.StopBridge.Timeline.point_profile`
- `PaperWitnessStopping.lean` · `QuantumLearning.PaperWitness.Stopping.positive`, `QuantumLearning.PaperWitness.Stopping.cap`, `QuantumLearning.PaperWitness.Stopping.weight`, `QuantumLearning.PaperWitness.Stopping.stock`, `QuantumLearning.PaperWitness.Stopping.strict`, `QuantumLearning.PaperWitness.Stopping.stopping_gain`, `QuantumLearning.PaperWitness.Stopping.estimator`, `QuantumLearning.PaperWitness.Stopping.optimal`, `QuantumLearning.PaperWitness.Stopping.maxima_three`, `QuantumLearning.PaperWitness.Stopping.angular_control`, `QuantumLearning.PaperWitness.Stopping.gain_three`
- `PaperWitnessMenus.lean` · `QuantumLearning.PaperWitness.Menus.prescribed`

### D074 · The measurement

**Lean** · Lines 1445–1457

The filter and readout amplitudes as well as their effect on a subsequent block.

- `StopBridgeQubit.lean` · `QuantumLearning.StopBridge.Qubit.keep_tangent`, `QuantumLearning.StopBridge.Qubit.stop_tangent`, `QuantumLearning.StopBridge.Qubit.filter_complete`, `QuantumLearning.StopBridge.Qubit.sign_povm`
- `StopBridgeFilters.lean` · `QuantumLearning.StopBridge.Block.early_trace`, `QuantumLearning.StopBridge.Block.emit_normalized`, `QuantumLearning.StopBridge.Block.filters`
- `StopBridgeRealQubit.lean` · `QuantumLearning.StopBridge.Circle.Rotation.continue_ray`, `QuantumLearning.StopBridge.Circle.Rotation.stop_ray`
- `StopBridgeMeasuredComplete.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Extended.attain`

### D075 · A maximum duration and a fixed set of durations

**Lean** · Lines 1459–1486 · S29

Comparison of time caps and fixed inventories, including the small-neighborhood and global estimation guarantees.

- `StopBridgeFixedPrice.lean` · `QuantumLearning.StopBridge.Prices.fixed_sharp`, `QuantumLearning.StopBridge.Prices.fixed_asymptotic`
- `StopBridgeHardPrice.lean` · `QuantumLearning.StopBridge.Prices.Budget.hard_lower`, `QuantumLearning.StopBridge.Prices.Budget.physical`
- `StopBridgeDyadPrice.lean` · `QuantumLearning.StopBridge.Dyadic.attainable`, `QuantumLearning.StopBridge.Dyadic.limited`, `QuantumLearning.StopBridge.Dyadic.price`, `QuantumLearning.StopBridge.Dyadic.ratio`, `QuantumLearning.StopBridge.Dyadic.zero`
- `StopBridgeGlobalStock.lean` · `QuantumLearning.StopBridge.Circle.global_price`
- `StopBridgeControlsGlobal.lean` · `QuantumLearning.StopBridge.Circle.Controls.rates`, `QuantumLearning.StopBridge.Circle.Controls.gain`, `QuantumLearning.StopBridge.Circle.Controls.global_price`
- `StopBridgeControlsRealization.lean` · `QuantumLearning.StopBridge.Circle.Controls.upper`, `QuantumLearning.StopBridge.Circle.Controls.equality`
- `PaperWitnessStopping.lean` · `QuantumLearning.PaperWitness.Stopping.positive`, `QuantumLearning.PaperWitness.Stopping.cap`, `QuantumLearning.PaperWitness.Stopping.weight`, `QuantumLearning.PaperWitness.Stopping.stock`, `QuantumLearning.PaperWitness.Stopping.strict`, `QuantumLearning.PaperWitness.Stopping.stopping_gain`, `QuantumLearning.PaperWitness.Stopping.estimator`, `QuantumLearning.PaperWitness.Stopping.optimal`, `QuantumLearning.PaperWitness.Stopping.maxima_three`, `QuantumLearning.PaperWitness.Stopping.angular_control`, `QuantumLearning.PaperWitness.Stopping.gain_three`
- `PaperAuditQDuration.lean` · `QuantumLearning.GatePair.Setup.scaled_limsup`, `QuantumLearning.GatePair.Setup.both_limits`, `QuantumLearning.GatePair.Tree.unit_contrast`, `QuantumLearning.GatePair.Tree.unit_success`, `QuantumLearning.GatePair.Setup.repeated_unit`, `QuantumLearning.StopBridge.Prices.CoherenceLimit.rounded_gain`

### D076 · Choosing between two known fields

**Lean** · Lines 1488–1525 · S30

The posterior recursion, the qubit construction and the bounds under stopping or a declared sequence.

- `ResetBridgeBench.lean` · `QuantumLearning.GatePair.Bench.Positive.reduce`
- `ResetBridgeRecursion.lean` · `QuantumLearning.GatePair.Tree.recursion`, `QuantumLearning.GatePair.Tree.arbitrary`, `QuantumLearning.GatePair.Tree.storage`
- `ResetBridgeLab.lean` · `QuantumLearning.GatePair.Setup.general_bound`, `QuantumLearning.GatePair.Setup.qubits_realize`, `QuantumLearning.GatePair.Setup.optimal`, `QuantumLearning.GatePair.Setup.optimal_declared`
- `ResetBridgeLower.lean` · `QuantumLearning.GatePair.Tree.stopping_bounds`
- `ResetBridgeTangentDecimal.lean` · `QuantumLearning.GatePair.Three.refined_root`, `QuantumLearning.GatePair.Three.probability_decimal`, `QuantumLearning.GatePair.Three.coefficient_decimal`
- `ResetBridgeFiniteReport.lean` · `QuantumLearning.GatePair.Three.FiniteTest.size`, `QuantumLearning.GatePair.Three.FiniteTest.validated`, `QuantumLearning.GatePair.Three.FiniteTest.reported_bounds`, `QuantumLearning.GatePair.Three.FiniteTest.sharpest_row`
- `PaperWitnessDuration.lean` · `QuantumLearning.PaperWitness.Duration.positive`, `QuantumLearning.PaperWitness.Duration.joint_limit`, `QuantumLearning.PaperWitness.Duration.positive_optimum`, `QuantumLearning.PaperWitness.Duration.profile`
- `PaperAuditQDuration.lean` · `QuantumLearning.GatePair.Setup.scaled_limsup`, `QuantumLearning.GatePair.Setup.both_limits`, `QuantumLearning.GatePair.Tree.unit_contrast`, `QuantumLearning.GatePair.Tree.unit_success`, `QuantumLearning.GatePair.Setup.repeated_unit`, `QuantumLearning.StopBridge.Prices.CoherenceLimit.rounded_gain`

### D077 · Does it ever pay to keep the old qubit?

**Lean** · Lines 1527–1557 · S31, S32

The gap for the six orders, the optimizing profiles and the limiting ratio.

- `ResetBridgeGap.lean` · `QuantumLearning.GatePair.Gap.Check.physical_gap`, `QuantumLearning.GatePair.Gap.Check.six_order_experiment`
- `ResetBridgeSixLists.lean` · `QuantumLearning.GatePair.Gap.Check.inventory`, `QuantumLearning.GatePair.Gap.Check.exact_calls`, `QuantumLearning.GatePair.Gap.Check.order_count`
- `ResetBridgeOperationalRatio.lean` · `QuantumLearning.GatePair.Setup.supremal_ratio`
- `ResetBridgePerformance.lean` · `QuantumLearning.GatePair.Setup.profile`
- `ResetBridgeProfileLimit.lean` · `QuantumLearning.GatePair.Tree.envelope_limit`
- `PaperWitnessDuration.lean` · `QuantumLearning.PaperWitness.Duration.positive`, `QuantumLearning.PaperWitness.Duration.joint_limit`, `QuantumLearning.PaperWitness.Duration.positive_optimum`, `QuantumLearning.PaperWitness.Duration.profile`
- `PaperWitnessConstructions.lean` · `QuantumLearning.PaperWitness.Constructions.archive`
- `PaperAuditQDuration.lean` · `QuantumLearning.GatePair.Setup.scaled_limsup`, `QuantumLearning.GatePair.Setup.both_limits`, `QuantumLearning.GatePair.Tree.unit_contrast`, `QuantumLearning.GatePair.Tree.unit_success`, `QuantumLearning.GatePair.Setup.repeated_unit`, `QuantumLearning.StopBridge.Prices.CoherenceLimit.rounded_gain`

### D078 · Learning an interactive quantum process

**Lean** · Lines 1559–1579 · S33

Finite histories, interactive learning and the sample cost in the unrestricted and independent settings.

- `ResetBridgeFiniteAllPorts.lean` · `QuantumLearning.Reset.FinitePorts.finite_ports`
- `ResetBridgeFiniteExplicit.lean` · `QuantumLearning.Reset.FinitePorts.Trimming.explicit`
- `ResetBridgeFiniteJointIntegral.lean` · `QuantumLearning.Reset.FinitePorts.JointMeasure.unrestricted`
- `ResetBridgeFiniteContinuous.lean` · `QuantumLearning.Reset.FinitePorts.JointMeasure.lower`
- `ResetBridgeFiniteProduct.lean` · `QuantumLearning.Reset.FinitePorts.Joint.lower`
- `ResetBridgePriorFinite.lean` · `QuantumLearning.Reset.CosinePrior.finite`
- `LearnBridgeMinimax.lean` · `QuantumLearning.Block.Learn.finite_rate`
- `PaperWitnessReuse.lean` · `QuantumLearning.PaperWitness.Reuse.any_port`, `QuantumLearning.PaperWitness.Reuse.live`

### D079 · Controlling a test selected after the fit

**Lean** · Lines 1581–1593

I use half the required tolerance for the raw estimate. For every test, half the sum of the absolute errors is then at most half the tolerance. A nearest physical process is within the full tolerance in total variation, even if I choose the test after seeing the fit.

- `LearnBridgeRelative.lean` · `QuantumLearning.Block.Learn.relative_net`
- `LearnBridgeProjection.lean` · `QuantumLearning.Block.Learn.nearest_exists`, `QuantumLearning.Block.Learn.nearest_bound`
- `LearnBridgeTransfer.lean` · `QuantumLearning.Block.Learn.all_tests`, `QuantumLearning.Block.Learn.all_effects`, `QuantumLearning.Block.Learn.raw_strategy`, `QuantumLearning.Block.Learn.scaled_effect`
- `LearnBridgeReferences.lean` · `QuantumLearning.Block.Learn.uniform_tests`
- `PaperAuditCalibrationWidth.lean` · `QuantumLearning.Block.Learn.half_width`, `QuantumLearning.Block.Learn.projected_at_half_width`
- `ResetBridgeFiniteAllPorts.lean` · `QuantumLearning.Reset.FinitePorts.finite_ports`
- `ResetBridgeFiniteExplicit.lean` · `QuantumLearning.Reset.FinitePorts.Trimming.explicit`
- `BlockTradeoffLaw.lean` · `QuantumLearning.Block.Last.Interactive.strategy`

### D080 · How to obtain the relative estimate

**Lean** · Lines 1595–1608

The layer measurement, the estimator conditional on its direction, unbiasedness and the net bound.

- `LearnBridgeLayers.lean` · `QuantumLearning.Block.Learn.Covers.layer`
- `LearnBridgeSphere.lean` · `QuantumLearning.Block.Learn.directional_law`
- `LearnBridgeAngularStatistic.lean` · `QuantumLearning.Block.Learn.angularScore_formula`
- `LearnBridgeUnbiased.lean` · `QuantumLearning.Block.Learn.unbiased_angle`
- `LearnBridgeTail.lean` · `QuantumLearning.Block.Learn.directional_tail`
- `LearnBridgeNet.lean` · `QuantumLearning.Block.Learn.unit_net`
- `LearnBridgeAccurate.lean` · `QuantumLearning.Block.Learn.accurate_readout`
- `LearnBridgePlan.lean` · `QuantumLearning.Block.Learn.directional_plan`

### D081 · Why feedback between trials does not remove the cost

**Lean** · Lines 1610–1621

Bayesian information inequality, trace information budget and arbitrary adaptive measurements of the interactive process.

- `ResetBridgePriorExactEnergy.lean` · `QuantumLearning.Reset.CosinePrior.exact_information`
- `ResetBridgePriorJointRecords.lean` · `QuantumLearning.Reset.CosinePrior.bayes_joint`
- `ResetBridgePriorMeasurable.lean` · `QuantumLearning.Reset.CosinePrior.Measured.vanTrees`
- `ResetBridgePriorTraceInfo.lean` · `QuantumLearning.Reset.CosinePrior.traceInformation_bound`
- `ResetBridgePriorArbitrary.lean` · `QuantumLearning.Reset.CosinePrior.unrestricted_measure`
- `ResetBridgePriorMinimax.lean` · `QuantumLearning.Reset.CosinePrior.minimax`

### D082 · Calibration for experiments chosen later

**Convention** · Lines 1623–1625

The calibration task specifies which later requests remain unknown to the laboratory.

- `ResetBridgePredictUniform.lean` · `QuantumLearning.Reset.CalibrationDecisions.all_lists`, `QuantumLearning.Reset.CalibrationDecisions.uniform_variation`, `QuantumLearning.Reset.CalibrationDecisions.infinite_weight`, `QuantumLearning.Reset.CalibrationDecisions.fixed_file`

### D083 · One fit for different coherence lengths

**Lean** · Lines 1627–1660 · S34

Uniformly valid fitted model, list and state-only costs, and the separate event and phase obstructions.

- `ResetBridgePredictSchedules.lean` · `QuantumLearning.Reset.CalibrationDecisions.request_max`
- `ResetBridgePredictUniform.lean` · `QuantumLearning.Reset.CalibrationDecisions.all_lists`, `QuantumLearning.Reset.CalibrationDecisions.uniform_variation`, `QuantumLearning.Reset.CalibrationDecisions.fixed_file`
- `ResetBridgeFitAll.lean` · `QuantumLearning.Reset.Reuse.Fit.physical_model`, `QuantumLearning.Reset.Reuse.Fit.all_schedules`
- `ResetBridgeFitSufficient.lean` · `QuantumLearning.Reset.Reuse.Fit.sufficient`, `QuantumLearning.Reset.Reuse.Fit.states_sufficient`
- `ResetBridgeObstructRare.lean` · `QuantumLearning.Reset.Reuse.Compete.Strategy.rate_advantage`
- `ResetBridgeObstructActive.lean` · `QuantumLearning.Reset.Reuse.Compete.Packet.arc_active`
- `PaperWitnessReuse.lean` · `QuantumLearning.PaperWitness.Reuse.schedules`, `QuantumLearning.PaperWitness.Reuse.paths`, `QuantumLearning.PaperWitness.Reuse.finite_fit`, `QuantumLearning.PaperWitness.Reuse.interior`

### D084 · Why the calibration guarantee composes

**Lean** · Lines 1662–1676 · S35

Information along a physical segment, integration and endpoint bounds including state-valued outputs.

- `ResetBridgeReuseBlock.lean` · `QuantumLearning.Reset.Reuse.block_info`, `QuantumLearning.Reset.Reuse.calibrated`, `QuantumLearning.Reset.Reuse.single_bound`
- `ResetBridgeReuseDistance.lean` · `QuantumLearning.Reset.Reuse.segment`
- `ResetBridgeReuseStateBound.lean` · `QuantumLearning.Reset.Reuse.state_segment`, `QuantumLearning.Reset.Reuse.list_segment`
- `PaperWitnessReuse.lean` · `QuantumLearning.PaperWitness.Reuse.separate`, `QuantumLearning.PaperWitness.Reuse.interior`

### D085 · Proof following Why the calibration guarantee composes

**Lean** · Lines 1678–1694

Information along a physical segment, integration and endpoint bounds including state-valued outputs.

- `ResetBridgeReuseBlock.lean` · `QuantumLearning.Reset.Reuse.block_info`, `QuantumLearning.Reset.Reuse.calibrated`, `QuantumLearning.Reset.Reuse.single_bound`
- `ResetBridgeReuseDistance.lean` · `QuantumLearning.Reset.Reuse.segment`
- `ResetBridgeReuseStateBound.lean` · `QuantumLearning.Reset.Reuse.state_segment`, `QuantumLearning.Reset.Reuse.list_segment`

### D086 · What the laboratory actually estimates

**Lean** · Lines 1696–1705

Real and complex confidence constraints, unwrapping at dyadic lengths, feasible intersection and total cost.

- `ResetBridgeFitRows.lean` · `QuantumLearning.Reset.Reuse.Fit.real_design`
- `ResetBridgeFitAxes.lean` · `QuantumLearning.Reset.Reuse.Fit.complex_design`
- `ResetBridgeFitUnwrap.lean` · `QuantumLearning.Reset.Reuse.Fit.unwrap`
- `ResetBridgeFitDyadic.lean` · `QuantumLearning.Reset.Reuse.Fit.real_dyadic`
- `ResetBridgeFitDoubling.lean` · `QuantumLearning.Reset.Reuse.Fit.phase_dyadic`
- `ResetBridgeFitIntersection.lean` · `QuantumLearning.Reset.Reuse.Fit.certify`
- `ResetBridgeFitCost.lean` · `QuantumLearning.Reset.Reuse.Fit.total_affordable`
- `ResetBridgeFitAccuracy.lean` · `QuantumLearning.Reset.Reuse.Fit.accurate_model`

### D087 · Calibrating for a decision to stop

**Lean** · Lines 1707–1729 · S36

Adaptive duration, the record and output bounds and the distinction between declared and stopped costs.

- `ResetBridgeRenewSplice.lean` · `QuantumLearning.Reset.Renewal.splice`
- `ResetBridgeRenewRenewal.lean` · `QuantumLearning.Reset.Renewal.renewal`
- `ResetBridgeRenewQuantum.lean` · `QuantumLearning.Reset.Renewal.quantum`
- `ResetBridgeRenewBellman.lean` · `QuantumLearning.Reset.Renewal.bellman`
- `ResetBridgeRenewDistance.lean` · `QuantumLearning.Reset.Renewal.segment`
- `ResetBridgeRenewBroad.lean` · `QuantumLearning.Reset.Renewal.broad_segment`
- `ResetBridgeRenewSeparated.lean` · `QuantumLearning.Reset.Renewal.separated_downstream`
- `ResetBridgeRenewRates.lean` · `QuantumLearning.Reset.Renewal.stopcost`
- `ResetBridgeRenewStateRates.lean` · `QuantumLearning.Reset.Renewal.states_stopcost`
- `ResetBridgeRenewDeclaredRates.lean` · `QuantumLearning.Reset.Renewal.declared_cost`
- `ResetBridgeRenewLogarithmic.lean` · `QuantumLearning.Reset.Renewal.logarithmic_cost`
- `ResetBridgeRenewThreshold.lean` · `QuantumLearning.Reset.Renewal.memory_threshold`
- `PaperWitnessReuse.lean` · `QuantumLearning.PaperWitness.Reuse.threshold`, `QuantumLearning.PaperWitness.Reuse.live`

### D088 · Proof following Calibrating for a decision to stop

**Lean** · Lines 1731–1752

Adaptive duration, the record and output bounds and the distinction between declared and stopped costs.

- `ResetBridgeRenewSplice.lean` · `QuantumLearning.Reset.Renewal.splice`
- `ResetBridgeRenewRenewal.lean` · `QuantumLearning.Reset.Renewal.renewal`
- `ResetBridgeRenewQuantum.lean` · `QuantumLearning.Reset.Renewal.quantum`
- `ResetBridgeRenewBellman.lean` · `QuantumLearning.Reset.Renewal.bellman`
- `ResetBridgeRenewDistance.lean` · `QuantumLearning.Reset.Renewal.segment`
- `ResetBridgeRenewBroad.lean` · `QuantumLearning.Reset.Renewal.broad_segment`
- `ResetBridgeRenewSeparated.lean` · `QuantumLearning.Reset.Renewal.separated_downstream`
- `ResetBridgeRenewRates.lean` · `QuantumLearning.Reset.Renewal.stopcost`
- `ResetBridgeRenewStateRates.lean` · `QuantumLearning.Reset.Renewal.states_stopcost`
- `ResetBridgeRenewDeclaredRates.lean` · `QuantumLearning.Reset.Renewal.declared_cost`
- `ResetBridgeRenewLogarithmic.lean` · `QuantumLearning.Reset.Renewal.logarithmic_cost`
- `ResetBridgeRenewThreshold.lean` · `QuantumLearning.Reset.Renewal.memory_threshold`

### D089 · When is learning under continuous control possible?

**Convention** · Lines 1754–1796 · S37

Definition of the class of controls and the operational notion of uniform learnability.

- `LearnBridgeCalibrationClass.lean` · `QuantumLearning.Calibration.uniform_iff`
- `LearnBridgeContinuousTheorem.lean` · `QuantumLearning.Control.full_control`
- `LearnBridgeMetricCriterion.lean` · `QuantumLearning.Control.Spin.Actual.Represents.criterion`
- `PaperWitnessContinuousControl.lean` · `QuantumLearning.PaperWitness.ContinuousControl.separated`, `QuantumLearning.PaperWitness.ContinuousControl.covered`, `QuantumLearning.PaperWitness.ContinuousControl.calibration`
- `PaperAuditFSpinParity.lean` · `QuantumLearning.Control.Spin.Actual.Parity.bounds`, `QuantumLearning.Control.Spin.Actual.Parity.dominates`, `QuantumLearning.Control.Spin.Actual.Parity.unit_factor`, `QuantumLearning.Control.Spin.Actual.Parity.mixture`, `QuantumLearning.Control.Spin.Actual.Parity.tally_eq`, `QuantumLearning.Control.Spin.Actual.Parity.physical`
- `PaperAuditFSpinComparison.lean` · `QuantumLearning.Control.Spin.Actual.Parity.contraction`, `QuantumLearning.Control.Spin.Actual.Parity.inverse`, `QuantumLearning.Control.Spin.Actual.Parity.separates`, `QuantumLearning.Control.Spin.Actual.Parity.resolves`, `QuantumLearning.Control.Spin.Actual.Parity.fixed_calibration`

### D090 · Why local measurements can decide the question

**Lean** · Lines 1798–1803

Two ordered strings, finite recovery, feedback and the equivalence between calibration and the compactness criterion.

- `LearnBridgeChoiFeedback.lean` · `QuantumLearning.Control.Feedback.choi_reduction`
- `LearnBridgeControlWindow.lean` · `QuantumLearning.Control.Feedback.control_window`
- `LearnBridgeFiniteInverse.lean` · `QuantumLearning.Control.Spin.finite_inverse`
- `LearnBridgeFeedbackCalibration.lean` · `QuantumLearning.Control.Feedback.continuous`
- `LearnBridgeSessionCalibration.lean` · `QuantumLearning.Control.Spin.Actual.continuous`
- `LearnBridgeMetricCriterion.lean` · `QuantumLearning.Control.Spin.Actual.metric_calibration`, `QuantumLearning.Control.Spin.Actual.Represents.criterion`
- `PaperAuditFSpinParity.lean` · `QuantumLearning.Control.Spin.Actual.Parity.bounds`, `QuantumLearning.Control.Spin.Actual.Parity.dominates`, `QuantumLearning.Control.Spin.Actual.Parity.unit_factor`, `QuantumLearning.Control.Spin.Actual.Parity.mixture`, `QuantumLearning.Control.Spin.Actual.Parity.tally_eq`, `QuantumLearning.Control.Spin.Actual.Parity.physical`
- `PaperAuditFSpinComparison.lean` · `QuantumLearning.Control.Spin.Actual.Parity.contraction`, `QuantumLearning.Control.Spin.Actual.Parity.inverse`, `QuantumLearning.Control.Spin.Actual.Parity.separates`, `QuantumLearning.Control.Spin.Actual.Parity.resolves`, `QuantumLearning.Control.Spin.Actual.Parity.fixed_calibration`

### D091 · Learning stationary Gaussian environments

**Lean** · Lines 1805–1819

Stationary Gaussian model, ordered covariances and finite realizations of the receiver laws.

- `LearnBridgeSpectrum.lean` · `QuantumLearning.Stationary.Spectrum.kernel_continuous`
- `LearnBridgeSpectralPair.lean` · `QuantumLearning.Stationary.Spectrum.Close.ordered`, `QuantumLearning.Stationary.Spectrum.Close.reversed`
- `LearnBridgeWickHistory.lean` · `QuantumLearning.Stationary.Wick.During.Realized.branch_bound`
- `LearnBridgeWickCubature.lean` · `QuantumLearning.Stationary.Wick.During.Tree.realized`
- `PaperAuditQModes.lean` · `QuantumLearning.Stationary.Spectrum.modes_pos`, `QuantumLearning.Stationary.Spectrum.mode_sum`, `QuantumLearning.Stationary.Spectrum.modes_iff_window`, `QuantumLearning.Stationary.MatrixLaw.modes_total`, `QuantumLearning.Stationary.MatrixLaw.trace_total`, `QuantumLearning.Stationary.Lab.zero_iff_modes`, `QuantumLearning.Stationary.Lab.outputs_iff_window`

### D092 · Which spectra can escape to high frequency?

**Lean** · Lines 1821–1832 · S38

Equivalence with decay of the local spectral mass and the experiment distinguishing an escaping line.

- `LearnBridgeEscapeModes.lean` · `QuantumLearning.Stationary.covered_of_escape`, `QuantumLearning.Stationary.escape_of_covered`
- `LearnBridgeEscapeCalibration.lean` · `QuantumLearning.Stationary.Wick.escape_class`
- `LearnBridgeFeedbackEscape.lean` · `QuantumLearning.Stationary.Wick.During.criterion`
- `LearnBridgeLabEscape.lean` · `QuantumLearning.Stationary.Lab.metric_escape`
- `LearnBridgeSpreadLimit.lean` · `QuantumLearning.Stationary.Examples.operational_limit`
- `PaperWitnessSpectralMass.lean` · `QuantumLearning.PaperWitness.SpectralMass.unit_mass`, `QuantumLearning.PaperWitness.SpectralMass.tail`, `QuantumLearning.PaperWitness.SpectralMass.finite_calibration`, `QuantumLearning.PaperWitness.SpectralMass.escapes`, `QuantumLearning.PaperWitness.SpectralMass.impossible`

### D093 · A transition at the first spectral moment

**Lean** · Lines 1834–1851 · S39

The ideal minimax rate with a moment budget and the two-stage experiment.

- `LearnBridgeLabMinimax.lean` · `QuantumLearning.Stationary.Lab.ideal_minimax`
- `LearnBridgeLabLimit.lean` · `QuantumLearning.Stationary.Lab.Limit.attained`, `QuantumLearning.Stationary.Lab.necessary`
- `LearnBridgeOperationalGaussian.lean` · `QuantumLearning.Stationary.Lines.Visible.gaussian_minimax`
- `LearnBridgeIdealSurveyPrice.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.survey_rate`, `QuantumLearning.Stationary.Wick.Readout.Plan.minimax`
- `PaperWitnessDetector.lean` · `QuantumLearning.PaperWitness.Detector.contrast`, `QuantumLearning.PaperWitness.Detector.price`, `QuantumLearning.PaperWitness.Detector.two_batches`
- `PaperAuditQDetector.lean` · `QuantumLearning.Stationary.Lab.one_batch_gap`, `QuantumLearning.Stationary.Lab.detector_power`, `QuantumLearning.Stationary.Lab.firstCount_nonneg`, `QuantumLearning.Stationary.Lab.uniform_first_moment`, `QuantumLearning.Stationary.Lab.false_count_threshold`
- `PaperAuditFLineDistance.lean` · `QuantumLearning.Stationary.Lines.Known.line_close`, `QuantumLearning.Stationary.Lines.Known.line_distance`
- `PaperAuditFLineFit.lean` · `QuantumLearning.Stationary.Lines.Known.repeated`, `QuantumLearning.Stationary.Lines.Known.known_line`, `QuantumLearning.Stationary.Lines.Known.proper`, `QuantumLearning.Stationary.Lines.Known.parameter_eq`, `QuantumLearning.Stationary.Lines.Known.projection`, `QuantumLearning.Stationary.Lines.Known.constant_nonneg`, `QuantumLearning.Stationary.Lines.Known.stability`, `QuantumLearning.Stationary.Lines.Known.trial`
- `PaperAuditFLineSearch.lean` · `QuantumLearning.Stationary.Lines.Known.known_lower`, `QuantumLearning.Stationary.Lines.Known.scan_lower`
- `PaperAuditFLineRatio.lean` · `QuantumLearning.Stationary.Lines.Known.specified`, `QuantumLearning.Stationary.Lines.Known.unknown_upper`, `QuantumLearning.Stationary.Lines.Known.search_penalty`
- `PaperAuditFDetector.lean` · `QuantumLearning.Stationary.Lab.odd_record`, `QuantumLearning.Stationary.Lab.zero_background`

### D094 · What to measure and where to spend the samples

**Lean** · Lines 1853–1867

Triangular taper, real modulations and discretization error in the measured coefficients.

- `LearnBridgeLagWindow.lean` · `QuantumLearning.Stationary.taper_lag`
- `LearnBridgeTriangleSplit.lean` · `QuantumLearning.Stationary.Dual.triangle_split`
- `LearnBridgeRealModulation.lean` · `QuantumLearning.Stationary.Spectrum.coefficient_parts`
- `LearnBridgeMeshAccuracy.lean` · `QuantumLearning.Stationary.Bands.Mesh.approximate`
- `PaperAuditQModes.lean` · `QuantumLearning.Stationary.Spectrum.modes_pos`, `QuantumLearning.Stationary.Spectrum.mode_sum`, `QuantumLearning.Stationary.Spectrum.modes_iff_window`, `QuantumLearning.Stationary.MatrixLaw.modes_total`, `QuantumLearning.Stationary.MatrixLaw.trace_total`, `QuantumLearning.Stationary.Lab.zero_iff_modes`, `QuantumLearning.Stationary.Lab.outputs_iff_window`

### D095 · Recovering a complex covariance with a rare outcome

**Lean** · Lines 1869–1876

Conversion of the two quadratures to probabilities, inversion and the variance bound.

- `LearnBridgeParityOverlap.lean` · `QuantumLearning.Stationary.Wick.Path.contrast_swap`, `QuantumLearning.Stationary.Wick.Path.odd_formula`, `QuantumLearning.Stationary.Wick.Path.even_formula`, `QuantumLearning.Stationary.Wick.Path.odd_diag`
- `LearnBridgeParitySettings.lean` · `QuantumLearning.Stationary.Wick.Readout.Budget.reconstruct`
- `LearnBridgeContrastInverse.lean` · `QuantumLearning.Stationary.Wick.Inverse.Small.exact`
- `LearnBridgeContrastStable.lean` · `QuantumLearning.Stationary.Wick.Inverse.Small.stable`
- `LearnBridgeParityMoments.lean` · `QuantumLearning.Stationary.Wick.Readout.Tuning.event_four`, `QuantumLearning.Stationary.Wick.Readout.Tuning.odd_four`
- `PaperAuditQModes.lean` · `QuantumLearning.Stationary.Spectrum.modes_pos`, `QuantumLearning.Stationary.Spectrum.mode_sum`, `QuantumLearning.Stationary.Spectrum.modes_iff_window`, `QuantumLearning.Stationary.MatrixLaw.modes_total`, `QuantumLearning.Stationary.MatrixLaw.trace_total`, `QuantumLearning.Stationary.Lab.zero_iff_modes`, `QuantumLearning.Stationary.Lab.outputs_iff_window`
- `PaperAuditFLineFit.lean` · `QuantumLearning.Stationary.Lines.Known.repeated`, `QuantumLearning.Stationary.Lines.Known.known_line`, `QuantumLearning.Stationary.Lines.Known.proper`, `QuantumLearning.Stationary.Lines.Known.parameter_eq`, `QuantumLearning.Stationary.Lines.Known.projection`, `QuantumLearning.Stationary.Lines.Known.constant_nonneg`, `QuantumLearning.Stationary.Lines.Known.stability`, `QuantumLearning.Stationary.Lines.Known.trial`

### D096 · Two batches

**Lean** · Lines 1878–1879

Frequency bands, pilot estimates, conditional second sample sizes and uniform error of the final fit.

- `LearnBridgePilotCount.lean` · `QuantumLearning.Stationary.Samples.count_mean`, `QuantumLearning.Stationary.Samples.envelope_mean`
- `LearnBridgeCutCount.lean` · `QuantumLearning.Stationary.Samples.cutcount`
- `LearnBridgeBandTail.lean` · `QuantumLearning.Stationary.Bands.Grouped.tail_four`
- `LearnBridgeFitTail.lean` · `QuantumLearning.Stationary.Bands.Table.accuracy`
- `LearnBridgeGaussianRate.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.gaussian_rate`
- `LearnBridgeIdealSurveyPrice.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.survey_rate`, `QuantumLearning.Stationary.Wick.Readout.Plan.minimax`

### D097 · Two lower bounds

**Lean** · Lines 1881–1882

Lower bounds from a fixed line and a hidden collection, including choices that depend on earlier outcomes.

- `LearnBridgeLineSearch.lean` · `QuantumLearning.Stationary.Lines.Fits.identify`
- `LearnBridgeLineVariance.lean` · `QuantumLearning.Stationary.Lines.Fits.known`, `QuantumLearning.Stationary.Lines.Fits.many`
- `LearnBridgeOperationalLower.lean` · `QuantumLearning.Stationary.Lines.Visible.Restricted.known`, `QuantumLearning.Stationary.Lines.Visible.Restricted.many`
- `LearnBridgeOperationalPacking.lean` · `QuantumLearning.Stationary.Lines.Visible.harmonic_cost`
- `LearnBridgeDetectorLower.lean` · `QuantumLearning.Stationary.Lines.Visible.gaussian_lower`

### D098 · When the detector sometimes returns the wrong bit

**Lean** · Lines 1884–1926 · S40

Detector counts at zero and nonzero background, the projected estimator, hard cap and matching cost lower bound.

- `LearnBridgeNoisyMinimax.lean` · `QuantumLearning.Stationary.Operational.noisy_minimax`, `QuantumLearning.Stationary.Operational.noisy_unrestricted`
- `LearnBridgeLabMinimax.lean` · `QuantumLearning.Stationary.Lab.noisy_minimax`
- `LearnBridgeDarkRisk.lean` · `QuantumLearning.Stationary.Dark.forecast`
- `LearnBridgeProjTotal.lean` · `QuantumLearning.Stationary.Dark.Project.risk_total`
- `LearnBridgeBillTotal.lean` · `QuantumLearning.Stationary.Dark.Billing.all_charges`
- `LearnBridgePlanMinimax.lean` · `QuantumLearning.Stationary.Dark.Plan.minimax`
- `PaperWitnessDetector.lean` · `QuantumLearning.PaperWitness.Detector.contrast`, `QuantumLearning.PaperWitness.Detector.price`, `QuantumLearning.PaperWitness.Detector.two_batches`
- `PaperAuditQDetector.lean` · `QuantumLearning.Stationary.Lab.one_batch_gap`, `QuantumLearning.Stationary.Lab.detector_power`, `QuantumLearning.Stationary.Lab.firstCount_nonneg`, `QuantumLearning.Stationary.Lab.uniform_first_moment`, `QuantumLearning.Stationary.Lab.false_count_threshold`
- `PaperAuditQFeedback.lean` · `QuantumLearning.Stationary.Lab.batch_ratio`, `QuantumLearning.Stationary.Lab.batch_divergence`
- `PaperAuditFDetector.lean` · `QuantumLearning.Stationary.Lab.odd_record`, `QuantumLearning.Stationary.Lab.zero_background`

### D099 · Measuring a tide at the Galactic Centre

**Model** · Lines 1928–1932

The retarded source and propagation interval define the adopted model. Unit transfer and the external astronomical inputs are assumptions.

- `DustRetarded.lean` · `QuantumLearning.Receiver.Grain.Orbit.retarded_history`
- `DustPast.lean` · `QuantumLearning.Receiver.Grain.solar_history`
- `DustRelease.lean` · `QuantumLearning.Receiver.Grain.Orbit.past_exposure`
- `DustFieldAgreement.lean` · `QuantumLearning.Receiver.Grain.Field.agreement`
- `DustFieldPointwise.lean` · `QuantumLearning.Receiver.Grain.Field.two_calculations`

### D100 · Two configurations of the same masses

**Model** · Lines 1934–1954

Lean checks the two eigenvalues, the exact energy maximum, the operator bound with arbitrary auxiliary space and the unbounded example under a mean constraint. Diameter, density, confinement and the incident field remain model inputs.

- `DustEpoch.lean` · `QuantumLearning.Receiver.Grain.Orbit.all_times`, `QuantumLearning.Receiver.Grain.Orbit.final_size`
- `DustDisplacement.lean` · `QuantumLearning.Receiver.Grain.truncation`, `QuantumLearning.Receiver.Grain.earth_motion`, `QuantumLearning.Receiver.Grain.concrete_motion`
- `DustDistance.lean` · `QuantumLearning.Receiver.Grain.distance_changes`
- `ReceiverDecisionQuadrupole.lean` · `QuantumLearning.Receiver.Decision.projection_cartesian`, `QuantumLearning.Receiver.Decision.right_angle`, `QuantumLearning.Receiver.Decision.size_limit`, `QuantumLearning.Receiver.Decision.finite_control`
- `ReceiverDecisionSI.lean` · `QuantumLearning.Receiver.Decision.moments`, `QuantumLearning.Receiver.Decision.unit_bounds`
- `ReceiverDecisionSpectrum.lean` · `QuantumLearning.Receiver.Decision.Confined.tide_entries`, `QuantumLearning.Receiver.Decision.Confined.twice`, `QuantumLearning.Receiver.Decision.Confined.axes`, `QuantumLearning.Receiver.Decision.Confined.spectrum`
- `ReceiverDecisionInteraction.lean` · `QuantumLearning.Receiver.Decision.Confined.interaction`, `QuantumLearning.Receiver.Decision.Confined.turn_energy`, `QuantumLearning.Receiver.Decision.Confined.difference`, `QuantumLearning.Receiver.Decision.Confined.energy_limit`, `QuantumLearning.Receiver.Decision.Confined.aligned`, `QuantumLearning.Receiver.Decision.Confined.maximum_energy`
- `ReceiverDecisionMean.lean` · `QuantumLearning.Receiver.Decision.Confined.mean_is_insufficient`, `QuantumLearning.Receiver.Decision.Confined.particle_mass`
- `ReceiverDecisionConfiguration.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.scalar_bound`, `QuantumLearning.Receiver.Decision.Confined.Geometry.multiplier_mem`, `QuantumLearning.Receiver.Decision.Confined.Geometry.act_apply`
- `ReceiverDecisionMultiply.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.symmetric`, `QuantumLearning.Receiver.Decision.Confined.Geometry.bounded`
- `ReceiverDecisionOperator.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.signal_bound`, `QuantumLearning.Receiver.Decision.Confined.Geometry.op_bound`, `QuantumLearning.Receiver.Decision.Confined.Geometry.frequency_bound`
- `ReceiverDecisionDriven.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.generator_symmetric`, `QuantumLearning.Receiver.Decision.Confined.Geometry.generator_rate`, `QuantumLearning.Receiver.Decision.Confined.Geometry.pulse_cost`
- `ReceiverDecisionChanging.lean` · `QuantumLearning.Receiver.Decision.Confined.Motion.separation`
- `ReceiverDecisionSampling.lean` · `QuantumLearning.Receiver.Decision.Confined.panel_point`, `QuantumLearning.Receiver.Decision.Confined.stored_coord`, `QuantumLearning.Receiver.Decision.Confined.three_values`, `QuantumLearning.Receiver.Decision.Confined.in_exposure`, `QuantumLearning.Receiver.Decision.Confined.sampled_value`
- `ReceiverDecisionProgrammed.lean` · `QuantumLearning.Receiver.Decision.Confined.recover_field`, `QuantumLearning.Receiver.Decision.Confined.programme_earth`, `QuantumLearning.Receiver.Decision.Confined.scaled_background`, `QuantumLearning.Receiver.Decision.Confined.offset_exact`, `QuantumLearning.Receiver.Decision.Confined.csv_to_receiver`
- `ReceiverDecisionSingleField.lean` · `QuantumLearning.Receiver.Decision.Confined.exact_advantages`, `QuantumLearning.Receiver.Decision.Confined.stored_displacement`, `QuantumLearning.Receiver.Decision.Confined.stored_encounter`, `QuantumLearning.Receiver.Decision.Confined.same_input`

### D101 · Is the Earth term present?

**Lean** · Lines 1956–1986 · S41

Universal final readout, known and fitted error bounds and the gain for perfect discrimination of the programmed waveform.

- `ReceiverDecisionUniversal.lean` · `QuantumLearning.Receiver.Decision.one_qubit`
- `ReceiverDecisionTide.lean` · `QuantumLearning.Receiver.Decision.tidal_experiment`, `QuantumLearning.Receiver.Decision.tidal_success`
- `ReceiverDecisionOptimal.lean` · `QuantumLearning.Receiver.Decision.probability`
- `ReceiverDecisionPhysical.lean` · `QuantumLearning.Receiver.Decision.earth_angles`
- `ReceiverDecisionOdds.lean` · `QuantumLearning.Receiver.Decision.known_excess`, `QuantumLearning.Receiver.Decision.fitted_excess`
- `ReceiverDecisionGain.lean` · `QuantumLearning.Receiver.Decision.gain_threshold`
- `ReceiverDecisionThreshold.lean` · `QuantumLearning.Receiver.Decision.calibrated_perfect`
- `ReceiverDecisionAdaptive.lean` · `QuantumLearning.Receiver.Decision.Confined.records_iff`, `QuantumLearning.Receiver.Decision.Confined.adaptive_schedule`
- `ReceiverDecisionActual.lean` · `QuantumLearning.Receiver.Decision.Confined.pulse_count`, `QuantumLearning.Receiver.Decision.Confined.seconds_pos`, `QuantumLearning.Receiver.Decision.Confined.duration`, `QuantumLearning.Receiver.Decision.Confined.physical_coefficient`, `QuantumLearning.Receiver.Decision.Confined.scale_pos`, `QuantumLearning.Receiver.Decision.Confined.incident`
- `ReceiverDecisionSchedule.lean` · `QuantumLearning.Receiver.Decision.Confined.schedule_phase`, `QuantumLearning.Receiver.Decision.Confined.signal_only`, `QuantumLearning.Receiver.Decision.Confined.admissible_train`, `QuantumLearning.Receiver.Decision.Confined.observe_law`, `QuantumLearning.Receiver.Decision.Confined.scheduled_decisions`
- `ReceiverDecisionProgrammed.lean` · `QuantumLearning.Receiver.Decision.Confined.recover_field`, `QuantumLearning.Receiver.Decision.Confined.programme_earth`, `QuantumLearning.Receiver.Decision.Confined.scaled_background`, `QuantumLearning.Receiver.Decision.Confined.offset_exact`, `QuantumLearning.Receiver.Decision.Confined.csv_to_receiver`
- `ReceiverDecisionAdvantages.lean` · `QuantumLearning.Receiver.Decision.Confined.baseline_mem`, `QuantumLearning.Receiver.Decision.Confined.shifted_wave`, `QuantumLearning.Receiver.Decision.Confined.known_ceiling`, `QuantumLearning.Receiver.Decision.Confined.either_ceiling`, `QuantumLearning.Receiver.Decision.Confined.admissible_readout`, `QuantumLearning.Receiver.Decision.Confined.achieved`
- `ReceiverDecisionSingleField.lean` · `QuantumLearning.Receiver.Decision.Confined.exact_advantages`, `QuantumLearning.Receiver.Decision.Confined.stored_displacement`, `QuantumLearning.Receiver.Decision.Confined.stored_encounter`, `QuantumLearning.Receiver.Decision.Confined.same_input`
- `PaperWitnessWaveform.lean` · `QuantumLearning.PaperWitness.Waveform.target_laws`, `QuantumLearning.PaperWitness.Waveform.criterion`, `QuantumLearning.PaperWitness.Waveform.actual`
- `PaperAuditFTradeoff.lean` · `QuantumLearning.Receiver.Decision.Tradeoff.upper`, `QuantumLearning.Receiver.Decision.Tradeoff.zero_false_alarm`, `QuantumLearning.Receiver.Decision.Tradeoff.certain_iff`, `QuantumLearning.Receiver.Decision.Tradeoff.single_schedule`

### D102 · What if I have the sign wrong?

**Lean** · Lines 1988–2001 · S42

Sign reversal, guaranteed probability for both signs, and loss relative to the known-sign case.

- `ReceiverDecisionSignDuhamel.lean` · `QuantumLearning.Receiver.Decision.bend_one`, `QuantumLearning.Receiver.Decision.second_bound`
- `ReceiverDecisionSignOffset.lean` · `QuantumLearning.Receiver.Decision.balanced_shift`, `QuantumLearning.Receiver.Decision.uniform_shift`, `QuantumLearning.Receiver.Decision.sign_upper`
- `ReceiverDecisionSignOptimal.lean` · `QuantumLearning.Receiver.Decision.both_signs`
- `ReceiverDecisionSignEarth.lean` · `QuantumLearning.Receiver.Decision.quadratic_excess`, `QuantumLearning.Receiver.Decision.sign_constant_background`
- `ReceiverDecisionKeptLottery.lean` · `QuantumLearning.Receiver.Decision.Confined.kept_centered`, `QuantumLearning.Receiver.Decision.Confined.include_lab`, `QuantumLearning.Receiver.Decision.Confined.kept_upper`, `QuantumLearning.Receiver.Decision.Confined.hidden_sign`
- `ReceiverDecisionSameSettings.lean` · `QuantumLearning.Receiver.Decision.Confined.one_schedule`, `QuantumLearning.Receiver.Decision.Confined.optimal_both`
- `ReceiverDecisionSingleField.lean` · `QuantumLearning.Receiver.Decision.Confined.exact_advantages`, `QuantumLearning.Receiver.Decision.Confined.stored_displacement`, `QuantumLearning.Receiver.Decision.Confined.stored_encounter`, `QuantumLearning.Receiver.Decision.Confined.same_input`
- `PaperWitnessWaveform.lean` · `QuantumLearning.PaperWitness.Waveform.optimum`
- `PaperAuditFMagnitude.lean` · `QuantumLearning.Receiver.Decision.Magnitude.local_bound`, `QuantumLearning.Receiver.Decision.Magnitude.magnitude_train`, `QuantumLearning.Receiver.Decision.Magnitude.both_directions`

### D103 · An experiment at any receiving date

**Lean** · Lines 2003–2015 · S43

At every receiving date the two-setting experiment achieves more than 96.25% of the best guaranteed advantage, including growing memory and finite randomization.

- `ReceiverDecisionCircleFloor.lean` · `QuantumLearning.Receiver.Decision.power_floor`
- `ReceiverDecisionCircleMinimax.lean` · `QuantumLearning.Receiver.Decision.circle_minimax`, `QuantumLearning.Receiver.Decision.all_dates`
- `ReceiverDecisionCircleHistory.lean` · `QuantumLearning.Receiver.Decision.same_radiation`
- `ReceiverDecisionKeptCircle.lean` · `QuantumLearning.Receiver.Decision.Confined.no_phase_choice`, `QuantumLearning.Receiver.Decision.Confined.circle_at_date`
- `ReceiverSkyReadout.lean` · `QuantumLearning.Receiver.Decision.Sky.balanced_mass`, `QuantumLearning.Receiver.Decision.Sky.signed_prob`, `QuantumLearning.Receiver.Decision.Sky.physical_pair`
- `ReceiverSkyDecode.lean` · `QuantumLearning.Receiver.Decision.Sky.action_positive`, `QuantumLearning.Receiver.Decision.Sky.axis_small`, `QuantumLearning.Receiver.Decision.Sky.undo_mass`, `QuantumLearning.Receiver.Decision.Sky.recover`, `QuantumLearning.Receiver.Decision.Sky.tagged_physical`
- `ReceiverSkyChord.lean` · `QuantumLearning.Receiver.Decision.Sky.qubit_chord`, `QuantumLearning.Receiver.Decision.Sky.any_reading`, `QuantumLearning.Receiver.Decision.Sky.roots_balanced`, `QuantumLearning.Receiver.Decision.Sky.isometry`
- `ReceiverSkyTags.lean` · `QuantumLearning.Receiver.Decision.Sky.tag_law`, `QuantumLearning.Receiver.Decision.Sky.weighted_roots`, `QuantumLearning.Receiver.Decision.Sky.tagged_roots`, `QuantumLearning.Receiver.Decision.Sky.observed_law`, `QuantumLearning.Receiver.Decision.Sky.observed_chord`, `QuantumLearning.Receiver.Decision.Sky.optimal_chord`
- `ReceiverSkyMetric.lean` · `QuantumLearning.Receiver.Decision.Sky.rotation_rate`, `QuantumLearning.Receiver.Decision.Sky.phase_rate`, `QuantumLearning.Receiver.Decision.Sky.record_rate`, `QuantumLearning.Receiver.Decision.Sky.instrument_bound`
- `ReceiverSkySize.lean` · `QuantumLearning.Receiver.Decision.Sky.factor_bounds`, `QuantumLearning.Receiver.Decision.Sky.phase_enclosure`, `QuantumLearning.Receiver.Decision.Sky.positive_info`, `QuantumLearning.Receiver.Decision.Sky.retained`
- `ReceiverSkySphere.lean` · `QuantumLearning.Receiver.Decision.Sky.angular_recovery`, `QuantumLearning.Receiver.Decision.Sky.all_directions`, `QuantumLearning.Receiver.Decision.Sky.full_measure`
- `ReceiverSkyTrajectory.lean` · `QuantumLearning.Receiver.Decision.Sky.wave_equal`, `QuantumLearning.Receiver.Decision.Sky.record_imp_wave`, `QuantumLearning.Receiver.Decision.Sky.path_imp_record`
- `ReceiverSkyDistinct.lean` · `QuantumLearning.Receiver.Decision.Sky.dark_symmetry`, `QuantumLearning.Receiver.Decision.Sky.signed_distinct`, `QuantumLearning.Receiver.Decision.Sky.record_eq_iff`, `QuantumLearning.Receiver.Decision.Sky.implement_signed`, `QuantumLearning.Receiver.Decision.Sky.readout_from_receiver`
- `ReceiverSkyEquivalence.lean` · `QuantumLearning.Receiver.Decision.Sky.equivalence`, `QuantumLearning.Receiver.Decision.Sky.one_experiment`
- `ReceiverSkyProduct.lean` · `QuantumLearning.Receiver.Decision.Sky.marginal`, `QuantumLearning.Receiver.Decision.Sky.joint_law`, `QuantumLearning.Receiver.Decision.Sky.root_formula`, `QuantumLearning.Receiver.Decision.Sky.joint_affinity`, `QuantumLearning.Receiver.Decision.Sky.product_distance`, `QuantumLearning.Receiver.Decision.Sky.small_roots`, `QuantumLearning.Receiver.Decision.Sky.product_rate`
- `ReceiverSkyPure.lean` · `QuantumLearning.Receiver.Decision.Sky.encoded_outcome`, `QuantumLearning.Receiver.Decision.Sky.encoded_unit`, `QuantumLearning.Receiver.Decision.Sky.encoded_chord`, `QuantumLearning.Receiver.Decision.Sky.all_instruments`, `QuantumLearning.Receiver.Decision.Sky.quantum_upper`
- `ReceiverSkyHidden.lean` · `QuantumLearning.Receiver.Decision.Sky.hidden_law`, `QuantumLearning.Receiver.Decision.Sky.extra_rate`, `QuantumLearning.Receiver.Decision.Sky.extended_law`, `QuantumLearning.Receiver.Decision.Sky.unchanged`, `QuantumLearning.Receiver.Decision.Sky.total_rate`, `QuantumLearning.Receiver.Decision.Sky.any_share`
- `ReceiverSkyReduction.lean` · `QuantumLearning.Receiver.Decision.Sky.unchanged_state`, `QuantumLearning.Receiver.Decision.Sky.attainable`, `QuantumLearning.Receiver.Decision.Sky.share_nonidentifiable`, `QuantumLearning.Receiver.Decision.Sky.no_positive_floor`
- `ReceiverSkyClassical.lean` · `QuantumLearning.Receiver.Decision.Sky.one_mass`, `QuantumLearning.Receiver.Decision.Sky.ordinary`
- `ReceiverSkyFisher.lean` · `QuantumLearning.Receiver.Decision.Sky.both_positive`, `QuantumLearning.Receiver.Decision.Sky.full_support`, `QuantumLearning.Receiver.Decision.Sky.ordinary_fisher`, `QuantumLearning.Receiver.Decision.Sky.finite_support`, `QuantumLearning.Receiver.Decision.Sky.finite_ambiguity`
- `ReceiverSkySolidAngle.lean` · `QuantumLearning.Receiver.Decision.Sky.point_and_pattern`, `QuantumLearning.Receiver.Decision.Sky.finite_points`
- `ReceiverSkyRotation.lean` · `QuantumLearning.Receiver.Decision.Sky.turn_solution`, `QuantumLearning.Receiver.Decision.Sky.turn_endpoint`, `QuantumLearning.Receiver.Decision.Sky.turn_determinant`, `QuantumLearning.Receiver.Decision.Sky.turn_counts`
- `ReceiverSkyCrossing.lean` · `QuantumLearning.Receiver.Decision.Sky.return_misses`, `QuantumLearning.Receiver.Decision.Sky.infall_hits`, `QuantumLearning.Receiver.Decision.Sky.crossing_record`, `QuantumLearning.Receiver.Decision.Sky.timed_record`
- `ReceiverSkyQuarter.lean` · `QuantumLearning.Receiver.Decision.Sky.orbit_reversal`, `QuantumLearning.Receiver.Decision.Sky.opposite_counts`
- `ReceiverSkyReversal.lean` · `QuantumLearning.Receiver.Decision.Sky.count_bounds`, `QuantumLearning.Receiver.Decision.Sky.same_total`
- `ReceiverSkyDifference.lean` · `QuantumLearning.Receiver.Decision.Sky.phase_unit`, `QuantumLearning.Receiver.Decision.Sky.gap_small`, `QuantumLearning.Receiver.Decision.Sky.cartesian`, `QuantumLearning.Receiver.Decision.Sky.relative_components`, `QuantumLearning.Receiver.Decision.Sky.gap_harmonic`, `QuantumLearning.Receiver.Decision.Sky.gap_wave`, `QuantumLearning.Receiver.Decision.Sky.gap_positive`
- `ReceiverSkyIncrement.lean` · `QuantumLearning.Receiver.Decision.Sky.vary_forcing`, `QuantumLearning.Receiver.Decision.Sky.evolve_increment`, `QuantumLearning.Receiver.Decision.Sky.trajectory_size`
- `ReceiverSkyLipschitz.lean` · `QuantumLearning.Receiver.Decision.Sky.displacement_gap`, `QuantumLearning.Receiver.Decision.Sky.displacement_residual`
- `ReceiverSkyStrict.lean` · `QuantumLearning.Receiver.Decision.Sky.shorter`, `QuantumLearning.Receiver.Decision.Sky.compress`
- `ReceiverSkyOpenSet.lean` · `QuantumLearning.Receiver.Decision.Sky.witness_open`, `QuantumLearning.Receiver.Decision.Sky.witness_nonempty`, `QuantumLearning.Receiver.Decision.Sky.witness_in`, `QuantumLearning.Receiver.Decision.Sky.positive_difference`
- `ReceiverSkyTransfer.lean` · `QuantumLearning.Receiver.Decision.Sky.transfer_bound`, `QuantumLearning.Receiver.Decision.Sky.strong_bound`
- `ReceiverSkyResidual.lean` · `QuantumLearning.Receiver.Decision.Sky.same_span`, `QuantumLearning.Receiver.Decision.Sky.same_size`, `QuantumLearning.Receiver.Decision.Sky.detailed_difference`, `QuantumLearning.Receiver.Decision.Sky.strong_axis`
- `ReceiverSkySeparate.lean` · `QuantumLearning.Receiver.Decision.Sky.endpoint_lower`, `QuantumLearning.Receiver.Decision.Sky.phase_moves_endpoint`, `QuantumLearning.Receiver.Decision.Sky.strict_contact`, `QuantumLearning.Receiver.Decision.Sky.labelled_difference`
- `ReceiverSkyIdentity.lean` · `QuantumLearning.Receiver.Decision.Sky.same_ceiling`, `QuantumLearning.Receiver.Decision.Sky.separate_fields`, `QuantumLearning.Receiver.Decision.Sky.endpoint_equivalent`, `QuantumLearning.Receiver.Decision.Sky.crossing_difference`, `QuantumLearning.Receiver.Decision.Sky.crossing_identifies`
- `ReceiverSkyExclusive.lean` · `QuantumLearning.Receiver.Decision.Sky.exclusive_ray`, `QuantumLearning.Receiver.Decision.Sky.exclusive_meas`, `QuantumLearning.Receiver.Decision.Sky.exclusive_inside`, `QuantumLearning.Receiver.Decision.Sky.exclusive_section`
- `ReceiverSkyTwin.lean` · `QuantumLearning.Receiver.Decision.Sky.rotate_ray`, `QuantumLearning.Receiver.Decision.Sky.turn_ray`, `QuantumLearning.Receiver.Decision.Sky.reciprocal_ray`, `QuantumLearning.Receiver.Decision.Sky.twin_error`
- `ReceiverSkyTwinIntegral.lean` · `QuantumLearning.Receiver.Decision.Sky.twin_cont`, `QuantumLearning.Receiver.Decision.Sky.twin_integral`
- `ReceiverSkySections.lean` · `QuantumLearning.Receiver.Decision.Sky.twin_section`, `QuantumLearning.Receiver.Decision.Sky.twin_area`, `QuantumLearning.Receiver.Decision.Sky.twin_probability`
- `ReceiverSkyEstimates.lean` · `QuantumLearning.Receiver.Decision.Sky.unique_bound`, `QuantumLearning.Receiver.Decision.Sky.twin_numbers`, `QuantumLearning.Receiver.Decision.Sky.numbers_at`, `QuantumLearning.Receiver.Decision.Sky.twin_same`
- `ReceiverSkyFraction.lean` · `QuantumLearning.Receiver.Decision.Sky.windowNumbers`, `QuantumLearning.Receiver.Decision.Sky.unique_range`, `QuantumLearning.Receiver.Decision.Sky.unique_symmetric`
- `ReceiverSkyReveal.lean` · `QuantumLearning.Receiver.Decision.Sky.erased_atoms`, `QuantumLearning.Receiver.Decision.Sky.valid_symbol`, `QuantumLearning.Receiver.Decision.Sky.erased_law`, `QuantumLearning.Receiver.Decision.Sky.blank`, `QuantumLearning.Receiver.Decision.Sky.unique_bit`
- `ReceiverSkyIntensity.lean` · `QuantumLearning.Receiver.Decision.Sky.erased_derivative`, `QuantumLearning.Receiver.Decision.Sky.erased_fisher`, `QuantumLearning.Receiver.Decision.Sky.relative_fisher`, `QuantumLearning.Receiver.Decision.Sky.mix_score`
- `ReceiverSkyReadBit.lean` · `QuantumLearning.Receiver.Decision.Sky.measured_values`, `QuantumLearning.Receiver.Decision.Sky.measured_slope`, `QuantumLearning.Receiver.Decision.Sky.bit_data_processing`
- `ReceiverSkyPointer.lean` · `QuantumLearning.Receiver.Decision.Sky.pointe_law`, `QuantumLearning.Receiver.Decision.Sky.read_law`, `QuantumLearning.Receiver.Decision.Sky.direct_read`, `QuantumLearning.Receiver.Decision.Sky.pointer_quantum_bound`, `QuantumLearning.Receiver.Decision.Sky.pointer_quantum_optimum`
- `ReceiverSkyShares.lean` · `QuantumLearning.Receiver.Decision.Sky.share_intervals`, `QuantumLearning.Receiver.Decision.Sky.measured_bit_fraction`, `QuantumLearning.Receiver.Decision.Sky.measured_q_fraction`, `QuantumLearning.Receiver.Decision.Sky.information_shares`
- `ReceiverSkyEvent.lean` · `QuantumLearning.Receiver.Decision.Sky.counts_same`, `QuantumLearning.Receiver.Decision.Sky.no_information`, `QuantumLearning.Receiver.Decision.Sky.no_count_bits`, `QuantumLearning.Receiver.Decision.Sky.same_overlap`, `QuantumLearning.Receiver.Decision.Sky.event_law`
- `ReceiverSkyIncoming.lean` · `QuantumLearning.Receiver.Decision.Sky.event_mass`, `QuantumLearning.Receiver.Decision.Sky.unique_mass`, `QuantumLearning.Receiver.Decision.Sky.orbit_record`, `QuantumLearning.Receiver.Decision.Sky.orbit_count`
- `ReceiverSkyBudget.lean` · `QuantumLearning.Receiver.Decision.Sky.symbol_yields`, `QuantumLearning.Receiver.Decision.Sky.orbit_shares`, `QuantumLearning.Receiver.Decision.Sky.orbit_percentages`
- `ReceiverSkyDirection.lean` · `QuantumLearning.Receiver.Decision.Sky.direction_meas`, `QuantumLearning.Receiver.Decision.Sky.direction_line`, `QuantumLearning.Receiver.Decision.Sky.direction_contains`, `QuantumLearning.Receiver.Decision.Sky.direction_avoids`, `QuantumLearning.Receiver.Decision.Sky.orbit_sets`, `QuantumLearning.Receiver.Decision.Sky.orbit_meas`
- `ReceiverSkyLaunch.lean` · `QuantumLearning.Receiver.Decision.Sky.partition_difference`, `QuantumLearning.Receiver.Decision.Sky.decision_split`, `QuantumLearning.Receiver.Decision.Sky.decision_ceiling`, `QuantumLearning.Receiver.Decision.Sky.decision_exact`
- `ReceiverSkyOrbitBit.lean` · `QuantumLearning.Receiver.Decision.Sky.orbit_direction`
- `ReceiverSkyReplay.lean` · `QuantumLearning.Receiver.Decision.Sky.reduced_replay`, `QuantumLearning.Receiver.Decision.Sky.blank_excludes`, `QuantumLearning.Receiver.Decision.Sky.replay_identity`
- `ReceiverSkyDecoder.lean` · `QuantumLearning.Receiver.Decision.Sky.decode_law`, `QuantumLearning.Receiver.Decision.Sky.nonzero_codewords`, `QuantumLearning.Receiver.Decision.Sky.separate_independent`, `QuantumLearning.Receiver.Decision.Sky.memory_floor`
- `ReceiverSkyRegister.lean` · `QuantumLearning.Receiver.Decision.Sky.orthogonal_law`, `QuantumLearning.Receiver.Decision.Sky.identity_register`, `QuantumLearning.Receiver.Decision.Sky.exact_register`, `QuantumLearning.Receiver.Decision.Sky.crossing_floor`
- `ReceiverSkyLabelLaw.lean` · `QuantumLearning.Receiver.Decision.Sky.conditional_law`, `QuantumLearning.Receiver.Decision.Sky.split_labels`
- `ReceiverSkyTagLaw.lean` · `QuantumLearning.Receiver.Decision.Sky.mark_fiber`, `QuantumLearning.Receiver.Decision.Sky.blank_fiber`, `QuantumLearning.Receiver.Decision.Sky.mark_meas`, `QuantumLearning.Receiver.Decision.Sky.overlap_blank`, `QuantumLearning.Receiver.Decision.Sky.mark_law`
- `ReceiverSkySufficient.lean` · `QuantumLearning.Receiver.Decision.Sky.area_weights`, `QuantumLearning.Receiver.Decision.Sky.common_mass`, `QuantumLearning.Receiver.Decision.Sky.rebuild_label`, `QuantumLearning.Receiver.Decision.Sky.recovery_law`, `QuantumLearning.Receiver.Decision.Sky.label_recovery`
- `ReceiverSkyLabels.lean` · `QuantumLearning.Receiver.Decision.Sky.record_distribution`, `QuantumLearning.Receiver.Decision.Sky.every_label_readout`
- `ReceiverSkyCrossingMemory.lean` · `QuantumLearning.Receiver.Decision.Sky.required_dimension`, `QuantumLearning.Receiver.Decision.Sky.incoming_statistics`
- `ReceiverSkyAverages.lean` · `QuantumLearning.Receiver.Decision.Sky.average_law`, `QuantumLearning.Receiver.Decision.Sky.average_zero`, `QuantumLearning.Receiver.Decision.Sky.average_witness`
- `ReceiverSkyRegionSplit.lean` · `QuantumLearning.Receiver.Decision.Sky.split_read`, `QuantumLearning.Receiver.Decision.Sky.part_good`, `QuantumLearning.Receiver.Decision.Sky.averaged_readout`
- `ReceiverSkyRepresentatives.lean` · `QuantumLearning.Receiver.Decision.Sky.position_representatives`, `QuantumLearning.Receiver.Decision.Sky.only_symbol`
- `ReceiverSkyPositionMemory.lean` · `QuantumLearning.Receiver.Decision.Sky.position_law`, `QuantumLearning.Receiver.Decision.Sky.full_position_memory`
- `ReceiverSkyContactTimes.lean` · `QuantumLearning.Receiver.Decision.Sky.along_plane`, `QuantumLearning.Receiver.Decision.Sky.continuous_track`, `QuantumLearning.Receiver.Decision.Sky.anyContact_compact`
- `ReceiverSkyContactGap.lean` · `QuantumLearning.Receiver.Decision.Sky.union_counts`, `QuantumLearning.Receiver.Decision.Sky.contact_gap`
- `ReceiverSkyCommonTrajectory.lean` · `QuantumLearning.Receiver.Decision.Sky.track_displacement`, `QuantumLearning.Receiver.Decision.Sky.endpoint_and_during`
- `ReceiverSkyOneExposure.lean` · `QuantumLearning.Receiver.Decision.Sky.common_exposure`
- `PaperWitnessConstructions.lean` · `QuantumLearning.PaperWitness.Constructions.rotations`, `QuantumLearning.PaperWitness.Constructions.archive`, `QuantumLearning.PaperWitness.Constructions.sky`, `QuantumLearning.PaperWitness.Constructions.positive_design`, `QuantumLearning.PaperWitness.Constructions.both_errors`

### D104 · How accurately must I know the waveform?

**Lean** · Lines 2017–2035 · S44

Worst waveform in the uncertainty class, the separating readout and the threshold for polynomial background models.

- `ReceiverDecisionFamilySupport.lean` · `QuantumLearning.Receiver.Decision.Family.support`
- `ReceiverDecisionFamilyReceiver.lean` · `QuantumLearning.Receiver.Decision.Family.robust`
- `ReceiverDecisionFamilyMinimax.lean` · `QuantumLearning.Receiver.Decision.Family.minimax`
- `ReceiverDecisionCutoffSummary.lean` · `QuantumLearning.Receiver.Decision.Drift.Cutoff.boundaries`, `QuantumLearning.Receiver.Decision.Drift.Cutoff.fixed_error`
- `ReceiverDecisionCutoffDetection.lean` · `QuantumLearning.Receiver.Decision.Drift.Cutoff.exact_test`
- `PaperWitnessWaveform.lean` · `QuantumLearning.PaperWitness.Waveform.robust`

### D105 · The gain from reading the qubit early

**Lean** · Lines 2037–2070

Information for the nominal waveform and the cost of the stated timing restrictions. The numerical calculation conditions on the supplied signal array.

- `ReceiverScale.lean` · `QuantumLearning.Receiver.scale_bounds`
- `ReceiverUnits.lean` · `QuantumLearning.Receiver.scaled_gain`
- `ReceiverFiveBest.lean` · `QuantumLearning.Receiver.Ceiling.attained`, `QuantumLearning.Receiver.stored_exact`, `QuantumLearning.Receiver.fixed_matches_feedback`
- `ReceiverDigits.lean` · `QuantumLearning.Receiver.normalized_margin`, `QuantumLearning.Receiver.compulsory_margin`
- `ReceiverCoupledWide.lean` · `QuantumLearning.Receiver.Robust.shared_error`

### D106 · The same full-strength visibility, but a different answer

**Lean** · Lines 2072–2073

The protected coherence and the timing comparison, including a proof of the strict optimum.

- `ReceiverProtectedTable.lean` · `QuantumLearning.Receiver.protected_range`, `QuantumLearning.Receiver.protected_endpoints`
- `ReceiverProtectedOptimum.lean` · `QuantumLearning.Receiver.protected_attained`, `QuantumLearning.Receiver.protected_one`
- `ReceiverOnlyOne.lean` · `QuantumLearning.Receiver.only_one`
- `ReceiverDigits.lean` · `QuantumLearning.Receiver.protected_margin`

### D107 · What would a grain record?

**Model** · Lines 2075–2081

The contact and capture models distinguish changes for individual pairs from changes in counts under a specified distribution.

- `DustContact.lean` · `QuantumLearning.Receiver.Grain.encounter`
- `DustUniformCounts.lean` · `QuantumLearning.Receiver.Grain.Uniform.Run.first_arrival`, `QuantumLearning.Receiver.Grain.Uniform.Run.newly_cross`
- `DustFocusPositive.lean` · `QuantumLearning.Receiver.Grain.Focus.positive_weight`
- `DustOrientation.lean` · `QuantumLearning.Receiver.Grain.Population.no_sign_rule`
- `KerrInclination.lean` · `QuantumLearning.Tidal.Flow.Infall.inclination`
- `KerrPlunge.lean` · `QuantumLearning.Tidal.Flow.radial_plunge`
- `ReceiverSkyRotation.lean` · `QuantumLearning.Receiver.Decision.Sky.turn_solution`, `QuantumLearning.Receiver.Decision.Sky.turn_endpoint`, `QuantumLearning.Receiver.Decision.Sky.turn_determinant`, `QuantumLearning.Receiver.Decision.Sky.turn_counts`
- `ReceiverSkyCrossing.lean` · `QuantumLearning.Receiver.Decision.Sky.return_misses`, `QuantumLearning.Receiver.Decision.Sky.infall_hits`, `QuantumLearning.Receiver.Decision.Sky.crossing_record`, `QuantumLearning.Receiver.Decision.Sky.timed_record`
- `ReceiverSkyQuarter.lean` · `QuantumLearning.Receiver.Decision.Sky.orbit_reversal`, `QuantumLearning.Receiver.Decision.Sky.opposite_counts`
- `ReceiverSkyReversal.lean` · `QuantumLearning.Receiver.Decision.Sky.count_bounds`, `QuantumLearning.Receiver.Decision.Sky.same_total`
- `ReceiverSkyIdentity.lean` · `QuantumLearning.Receiver.Decision.Sky.same_ceiling`, `QuantumLearning.Receiver.Decision.Sky.separate_fields`, `QuantumLearning.Receiver.Decision.Sky.endpoint_equivalent`, `QuantumLearning.Receiver.Decision.Sky.crossing_difference`, `QuantumLearning.Receiver.Decision.Sky.crossing_identifies`
- `PaperAuditRings.lean` · `QuantumLearning.Receiver.Grain.Population.equal_on_radius`, `QuantumLearning.Receiver.Grain.Population.sign_from_east`

### D108 · Constants in the binary comparison

**Lean** · Lines 2082–2106

Finite scalar bounds for the identical-copy construction.

- `PhasePower.lean` · `QuantumLearning.Phase.power_bounds`, `QuantumLearning.Phase.power_lower`
- `PhaseGrid.lean` · `QuantumLearning.PhaseGrid.visibility`, `QuantumLearning.PhaseGrid.geometric_tail`, `QuantumLearning.PhaseGrid.bin_bound`
- `PhaseDiscount.lean` · `QuantumLearning.Phase.discount`
- `PhaseDilution.lean` · `QuantumLearning.Phase.dilution`

### D109 · From an amplitude derivative to a physical phase

**Guide** · Lines 2108–2110

The one-copy program is related to a derivative of a purification and two feasible readouts.

- `FisherQuotient.lean` · `Phase.Metrology.optimal_amplitude`
- `FisherThirty.lean` · `Phase.Metrology.upper_thirty`

### D110 · One-copy information, including rank changes

**Lean** · Lines 2112–2124

The rank-deficient derivative, optimal observable on the support, primal program and the nearly optimal regular one-copy measurement.

- `FisherCurve.lean` · `Phase.Metrology.admissible_of_psd_curve`, `Phase.Metrology.kernel_compression`
- `FisherSpectrum.lean` · `Phase.Metrology.half_sld`
- `FisherSLD.lean` · `Phase.Metrology.optimal_at_test`
- `FisherProgram.lean` · `Phase.Metrology.program_bound`
- `FisherQuotient.lean` · `Phase.Metrology.quotient_identity`
- `FisherDesign.lean` · `Phase.Metrology.first_program_eq`
- `FisherRegular.lean` · `Phase.Metrology.regular_fraction`

### D111 · Cross terms of the tensor derivative

**Lean** · Lines 2126–2152

Positive completions control the crossed terms and the possible change in total weight. The residual estimate permits a derivative outside the normalized tangent space.

- `FisherResidue.lean` · `Phase.Metrology.flat_completion`, `Phase.Metrology.residue`
- `FisherSlots.lean` · `Phase.Metrology.single_marginal`, `Phase.Metrology.tail_marginal`
- `FisherExpansion.lean` · `Phase.Metrology.energy_expansion`, `Phase.Metrology.mixed_vanish`
- `FisherRecursion.lean` · `Phase.Metrology.energy_step`, `Phase.Metrology.energy_rec`
- `FisherUpper.lean` · `Phase.Metrology.residual_upper`

### D112 · Aligning two laboratories

**Lean** · Lines 2154–2197

The common gauge and signed tester, alignment of both purifications and recovery of a physical quadrature.

- `FisherAlignment.lean` · `Phase.Metrology.recovered_phase`
- `FisherArms.lean` · `Phase.Metrology.branch_phase`, `Phase.Metrology.branch_difference`
- `FisherSaddle.lean` · `Phase.Metrology.saddle_fit`
- `FisherMinimax.lean` · `Phase.Metrology.common_threshold`
- `FisherScore.lean` · `Phase.Metrology.recovered_score`
- `FisherUpper.lean` · `Phase.Metrology.upper_experiment`

### D113 · A rational bound on the remaining scalar maximum

**Lean** · Lines 2199–2206

Both substitutions, all thirty coefficient bounds and the resulting scalar inequality.

- `FisherConstant.lean` · `Phase.Metrology.rational_bound`, `Phase.Metrology.coefficient_sum`, `Phase.Metrology.design_slack`
- `PaperDetailCoefficients.lean` · `QuantumLearning.PaperDetail.coefficients`, `QuantumLearning.PaperDetail.coefficient_bound`

### D114 · Optimizing the readout of one coherence

**Lean** · Lines 2208–2232

The final measurement and product-rule bound include unit-modulus and zero-slope positions.

- `ResetBridgeFringeSLD.lean` · `QuantumLearning.GuardedPhase.Fringe.sld_equation`
- `ResetBridgeFringeMaximum.lean` · `QuantumLearning.GuardedPhase.Fringe.measurement_bound`
- `ResetBridgeFringePOVM.lean` · `QuantumLearning.GuardedPhase.Fringe.maximum`
- `ResetBridgeFringeDisk.lean` · `QuantumLearning.GuardedPhase.Fringe.unit_boundary`
- `ResetBridgeFringePhase.lean` · `QuantumLearning.GuardedPhase.Fringe.local_bound`
- `ResetBridgeFringeProduct.lean` · `QuantumLearning.GuardedPhase.Fringe.combine`
- `ResetBridgeFringeEach.lean` · `QuantumLearning.GuardedPhase.Fringe.each`

### D115 · Bounds with a choice of independent devices

**Guide** · Lines 2234–2234

Comparison for allowed sequences of independent devices.

- `WordFamilyList.lean` · `QuantumLearning.WordFamily.list_ten`
- `WordBinaryNetwork.lean` · `QuantumLearning.WordBinary.network_sixth`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.fixed_estimation`
- `PaperAuditNineList.lean` · `QuantumLearning.Nine.list_nine`
- `PaperAuditNinePhysical.lean` · `QuantumLearning.RepeatedReadout.fixed_ninth`
- `PaperAuditNineChoice.lean` · `QuantumLearning.Nine.nine_values`, `QuantumLearning.Nine.upper_nine`, `QuantumLearning.Nine.nine`, `QuantumLearning.Nine.guarantee_nine`, `QuantumLearning.Nine.fixed_choice_nine`

### D116 · A common assignment for all sequences

**Lean** · Lines 2236–2250

The dual assignment is the same wherever a slot occurs. The disk bound applies to the entire tester.

- `WordBinaryCompletion.lean` · `QuantumLearning.WordBinary.equal_completion`
- `WordBinaryRoot.lean` · `QuantumLearning.WordBinary.common_assignment`
- `WordBinaryCommon.lean` · `QuantumLearning.WordBinary.common`, `QuantumLearning.WordBinary.disk`
- `WordBinaryPolynomial.lean` · `QuantumLearning.WordBinary.outcome_sum`, `QuantumLearning.WordBinary.outcome_disk`
- `WordBinaryUpper.lean` · `QuantumLearning.WordBinary.upper`

### D117 · Two-point interpolation by one physical coherence

**Lean** · Lines 2252–2282

Interpolation at just two points gives feasible multipliers and the fixed-design contrast.

- `WordBinaryAffine.lean` · `QuantumLearning.WordBinary.interpolate_plus`, `QuantumLearning.WordBinary.interpolate_minus`
- `WordBinaryProduct.lean` · `QuantumLearning.WordBinary.tuned_norm`, `QuantumLearning.WordBinary.contrast`, `QuantumLearning.WordBinary.sixth`
- `WordBinaryMatrix.lean` · `QuantumLearning.WordBinary.fit_cross`, `QuantumLearning.WordBinary.design_sixth`
- `WordBinaryNetwork.lean` · `QuantumLearning.WordBinary.Certificate.physical`

### D118 · How do I get from a sixth to a fifth?

**Lean** · Lines 2284–2320

A single assignment normalizes the sum over all lists. The odd part of the signed polynomial stays in an ellipse. Applying Schwarz’s lemma to a cubic gives a bound proportional to the optimum, including for arbitrarily small contrasts.

- `PaperAuditFifthBudget.lean` · `QuantumLearning.Fifth.allowance_pos`, `QuantumLearning.Fifth.line_bound`, `QuantumLearning.Fifth.support_bound`
- `PaperAuditFifthCubic.lean` · `QuantumLearning.Fifth.ellipse_cartesian`, `QuantumLearning.Fifth.flatten_ellipse`
- `PaperAuditFifthDisk.lean` · `QuantumLearning.Fifth.enlarged_disk`, `QuantumLearning.Fifth.exp_budget`, `QuantumLearning.Fifth.exp_short`
- `PaperAuditFifthSeries.lean` · `QuantumLearning.Fifth.sinh_modulus`, `QuantumLearning.Fifth.remainder_modulus`, `QuantumLearning.Fifth.coupled`
- `PaperAuditFifthSchwarz.lean` · `QuantumLearning.Fifth.ellipse_odd`, `QuantumLearning.Fifth.ellipse_schwarz`, `QuantumLearning.Fifth.signed_bound`
- `PaperAuditFifthPolynomial.lean` · `QuantumLearning.Fifth.output_disk`, `QuantumLearning.Fifth.output_ellipse`, `QuantumLearning.Fifth.test_upper`

### D119 · What must the classical search return?

**Lean** · Lines 2322–2354

I score the list returned by the classical search. For a certified approximation fraction α, the denominator charges the loss on the returned list and a fixed charge scaled by α.

- `PaperAuditFifthProgram.lean` · `QuantumLearning.Fifth.allowance_continuous`, `QuantumLearning.Fifth.scaleEq_smul`, `QuantumLearning.Fifth.Ray.positive`, `QuantumLearning.Fifth.Ray.recover`, `QuantumLearning.Fifth.Ray.parameterization`, `QuantumLearning.Fifth.Ray.values`, `QuantumLearning.Fifth.Ray.attained`
- `PaperAuditFifthGrid.lean` · `QuantumLearning.Fifth.optimum_exists`, `QuantumLearning.Fifth.projected_max`
- `PaperAuditFifthWinner.lean` · `QuantumLearning.Fifth.grid_price`, `QuantumLearning.Fifth.grid_design`
- `PaperAuditFifthTarget.lean` · `QuantumLearning.Fifth.target_max`, `QuantumLearning.Fifth.increasing`
- `ListMenu.lean` · `QuantumLearning.FifthSearch.legal`, `QuantumLearning.FifthSearch.score`, `QuantumLearning.FifthSearch.returned_bound`
- `ListFee.lean` · `QuantumLearning.FifthSearch.fee_pos`, `QuantumLearning.FifthSearch.full`, `QuantumLearning.FifthSearch.available`, `QuantumLearning.FifthSearch.ratio_eq`
- `ListDirections.lean` · `QuantumLearning.FifthSearch.grid_witness`
- `ListWinner.lean` · `QuantumLearning.FifthSearch.best_score`, `QuantumLearning.FifthSearch.search_price`, `QuantumLearning.FifthSearch.search_target`
- `ListExact.lean` · `QuantumLearning.FifthSearch.choice_one`, `QuantumLearning.FifthSearch.exact_search`

### D120 · How long do I use the qubit?

**Lean** · Lines 2356–2392

The best score determines the exposure. I set the phase and exposure before the first call and pay for the resulting loss of visibility.

- `PaperAuditFifthAdjustment.lean` · `QuantumLearning.Fifth.price_pos`, `QuantumLearning.Fifth.price_small`, `QuantumLearning.Fifth.move_left`, `QuantumLearning.Fifth.adjusted_of_real`, `QuantumLearning.Fifth.energy_credit`
- `PaperAuditFifthCredit.lean` · `QuantumLearning.Fifth.discount`, `QuantumLearning.Fifth.tangent`, `QuantumLearning.Fifth.charge_bound`, `QuantumLearning.Fifth.slot_upper`
- `PaperAuditFifthRotate.lean` · `QuantumLearning.Fifth.weight_rotate`, `QuantumLearning.Fifth.baseline`, `QuantumLearning.Fifth.adjust`
- `PaperAuditFifthAccumulation.lean` · `QuantumLearning.Fifth.charge_mono`, `QuantumLearning.Fifth.range_portion`, `QuantumLearning.Fifth.penalty_nonneg`, `QuantumLearning.Fifth.total_charge`, `QuantumLearning.Fifth.product_discount`
- `PaperAuditFifthProjection.lean` · `QuantumLearning.Fifth.contrast_eq`, `QuantumLearning.Fifth.projected`, `QuantumLearning.Fifth.improve`
- `PaperAuditFifthPrice.lean` · `QuantumLearning.Fifth.break_budget`, `QuantumLearning.Fifth.angle`
- `ListTime.lean` · `QuantumLearning.FifthSearch.loss_price`, `QuantumLearning.FifthSearch.time_ok`
- `ListVisibility.lean` · `QuantumLearning.FifthSearch.small_sine`, `QuantumLearning.FifthSearch.reduced_visibility`
- `ListMeasured.lean` · `QuantumLearning.FifthSearch.scaled_gap`, `QuantumLearning.FifthSearch.adjust_price`, `QuantumLearning.FifthSearch.measured`

### D121 · Checking the fraction

**Lean** · Lines 2394–2419

The endpoint and polynomial inequalities leave at least one fifth of the optimal binary advantage with exact selection. A certified fraction α gives α/5.

- `PaperAuditFifthSine.lean` · `QuantumLearning.Fifth.exp_lower`, `QuantumLearning.Fifth.sin_lower`
- `PaperAuditFifthFactor.lean` · `QuantumLearning.Fifth.coefficient_bound`, `QuantumLearning.Fifth.base_one`, `QuantumLearning.Fifth.factor`
- `PaperAuditFifthExposure.lean` · `QuantumLearning.Fifth.exposure_ok`, `QuantumLearning.Fifth.gap_fifth`
- `PaperAuditFifthDesign.lean` · `QuantumLearning.Fifth.fitted_gap`, `QuantumLearning.Fifth.realize_gap`, `QuantumLearning.Fifth.design_fifth`
- `PaperAuditFifthChoice.lean` · `QuantumLearning.Fifth.trivial_gap`, `QuantumLearning.Fifth.family_fifth`, `QuantumLearning.Fifth.comparison`
- `PaperAuditFifthChord.lean` · `QuantumLearning.Fifth.endpoint_one`, `QuantumLearning.Fifth.endpoint_zero`, `QuantumLearning.Fifth.chord`
- `PaperAuditFifthNetwork.lean` · `QuantumLearning.Fifth.network_fifth`
- `PaperAuditFifthMargin.lean` · `QuantumLearning.Fifth.margin_pos`
- `PaperAuditFifthVisibility.lean` · `QuantumLearning.Fifth.sin_factor_nonneg`, `QuantumLearning.Fifth.vis_bound`
- `ListCertificate.lean` · `QuantumLearning.FifthSearch.nonnegative_score`, `QuantumLearning.FifthSearch.implement_mark`, `QuantumLearning.FifthSearch.mark_bounds`
- `ListPhysical.lean` · `QuantumLearning.FifthSearch.scale_search`, `QuantumLearning.FifthSearch.broad_range`

### D122 · A polynomial in the amplitude derivative

**Lean** · Lines 2421–2444

The common amplitude derivative yields the polynomial bound after normalizing on a shared deterministic assignment.

- `WordFamilyHilbert.lean` · `QuantumLearning.WordFamily.factors`, `QuantumLearning.WordFamily.pack_deriv`
- `WordFamilyTensor.lean` · `QuantumLearning.WordFamily.tensor_deriv`, `QuantumLearning.WordFamily.tensor_mono`
- `WordFamilyAmplitude.lean` · `QuantumLearning.WordFamily.amplitude_entire`, `QuantumLearning.WordFamily.amplitude_norm`, `QuantumLearning.WordFamily.Test.weighted_norm`
- `WordContourSum.lean` · `QuantumLearning.WordContour.test_bound`
- `PaperAuditNineAssign.lean` · `QuantumLearning.Nine.assign_prices`
- `PaperAuditNineTest.lean` · `QuantumLearning.Nine.certificate_nine`, `QuantumLearning.Nine.fisher_lt_nine`, `QuantumLearning.Nine.fisher_le_nine`, `QuantumLearning.Nine.information_le_nine`

### D123 · Turning a private derivative into a measured phase

**Lean** · Lines 2446–2491

The weighted saddle, centered columns and physical phase have the same initial derivative before choosing the auxiliary scale.

- `WordArmsSaddle.lean` · `QuantumLearning.WordArms.joint_saddle`
- `WordArmsMinimum.lean` · `QuantumLearning.WordArms.minimum`
- `WordArmsOptimum.lean` · `QuantumLearning.WordArms.joint_optimum`
- `WordArmsHorizontal.lean` · `QuantumLearning.WordArms.horizontal_min`, `QuantumLearning.WordArms.recover_threshold`
- `WordArmsTesters.lean` · `QuantumLearning.WordArms.Signed.realize`
- `WordArmsScalar.lean` · `QuantumLearning.WordArms.aligned`
- `PaperAuditNineCubic.lean` · `QuantumLearning.Nine.from_poly`, `QuantumLearning.Nine.certify`
- `PaperAuditNineColumn.lean` · `QuantumLearning.Nine.column`
- `PaperAuditNineSlot.lean` · `QuantumLearning.Nine.one_slot`
- `PaperAuditNineRecover.lean` · `QuantumLearning.Nine.produce`
- `PaperAuditNineOptimum.lean` · `QuantumLearning.Nine.optimal_price`, `QuantumLearning.Nine.face`, `QuantumLearning.Nine.price_phase`

### D124 · Which columns lose information?

**Lean** · Lines 2493–2509

The same column determines both losses. Completing the square and summing bounds each slot.

- `PaperAuditNineColumn.lean` · `QuantumLearning.Nine.column`
- `PaperAuditNineSlot.lean` · `QuantumLearning.Nine.one_slot`
- `PaperAuditNineRecover.lean` · `QuantumLearning.Nine.produce`
- `PaperAuditNineOptimum.lean` · `QuantumLearning.Nine.optimal_price`, `QuantumLearning.Nine.face`, `QuantumLearning.Nine.price_phase`

### D125 · Bounding the derivative on a contour

**Lean** · Lines 2511–2568

The contour, series coefficients and analytic derivative estimate give the uniform bound.

- `WordContourDisk.lean` · `QuantumLearning.WordContour.lift_analytic`, `QuantumLearning.WordContour.contour_mean`
- `WordContourSeries.lean` · `QuantumLearning.WordContour.mean_eq_corr`
- `WordContourAnalytic.lean` · `QuantumLearning.WordContour.weighted_bound`, `QuantumLearning.WordContour.information_bound`
- `WordContourScalar.lean` · `QuantumLearning.WordContour.factor_ten`
- `WordFamilyUpper.lean` · `QuantumLearning.WordFamily.Test.information_le`
- `PaperAuditNineCubic.lean` · `QuantumLearning.Nine.from_poly`, `QuantumLearning.Nine.certify`
- `PaperAuditNineSecant.lean` · `QuantumLearning.Nine.secant`, `QuantumLearning.Nine.slice`, `QuantumLearning.Nine.tail`
- `PaperAuditNineRows.lean` · `QuantumLearning.Nine.rowLow`, `QuantumLearning.Nine.rowMid`, `QuantumLearning.Nine.rowNext`, `QuantumLearning.Nine.rowTurn`, `QuantumLearning.Nine.rowFar`, `QuantumLearning.Nine.rowEnd`, `QuantumLearning.Nine.rowTail`
- `PaperAuditNinePrice.lean` · `QuantumLearning.Nine.spend`, `QuantumLearning.Nine.word_price`
- `PaperAuditNineSum.lean` · `QuantumLearning.Nine.sum_estimate`
- `PaperAuditNineAnalytic.lean` · `QuantumLearning.Nine.comparison`, `QuantumLearning.Nine.analytic_bound`, `QuantumLearning.Nine.measurement_bound`, `QuantumLearning.Nine.measurement_bound_limit`
- `PaperAuditNineTest.lean` · `QuantumLearning.Nine.certificate_nine`, `QuantumLearning.Nine.fisher_lt_nine`, `QuantumLearning.Nine.fisher_le_nine`, `QuantumLearning.Nine.information_le_nine`

### D126 · Which quantity do I want to know?

**Lean** · Lines 2570–2572

The comparator can be fixed in advance, or chosen separately for each direction. The information guarantee distinguishes these two orders of choice.

- `PaperAuditSeveralRank.lean` · `QuantumLearning.Several.Fisher.retain`
- `PaperAuditSeveralUniversal.lean` · `QuantumLearning.Several.Fisher.implement`, `QuantumLearning.Several.Fisher.universal`
- `PaperAuditSeveralAll.lean` · `QuantumLearning.Several.Fisher.experiment`, `QuantumLearning.Several.Fisher.every_direction`

### D127 · A response with unit variance budget

**Lean** · Lines 2574–2589

A centered report of bounded variance has a mean derivative in a convex set. Randomizing over finitely many settings implements a scaled target derivative.

- `PaperAuditSeveralScore.lean` · `QuantumLearning.Several.Fisher.decompose`, `QuantumLearning.Several.Fisher.row`, `QuantumLearning.Several.Fisher.direction`, `QuantumLearning.Several.Fisher.score_joint`
- `PaperAuditSeveralMatrix.lean` · `QuantumLearning.Several.Fisher.nonnegative`, `QuantumLearning.Several.Fisher.matrix_bound`, `QuantumLearning.Several.Fisher.represented`
- `PaperAuditSeveralForm.lean` · `QuantumLearning.Several.Fisher.projected`, `QuantumLearning.Several.Fisher.cancel`, `QuantumLearning.Several.Fisher.compare`
- `PaperAuditSeveralMixture.lean` · `QuantumLearning.Several.Fisher.lottery`, `QuantumLearning.Several.Fisher.slopes`, `QuantumLearning.Several.Fisher.design`, `QuantumLearning.Several.Fisher.draw`, `QuantumLearning.Several.Fisher.whole`
- `PaperAuditSeveralPlan.lean` · `QuantumLearning.Several.Fisher.plan`
- `PaperAuditSeveralAxes.lean` · `QuantumLearning.Several.Fisher.along`, `QuantumLearning.Several.Fisher.rich`
- `PaperAuditSeveralPrograms.lean` · `QuantumLearning.Several.Fisher.design_all`
- `PaperAuditSeveralSpanning.lean` · `QuantumLearning.Several.Fisher.separates`, `QuantumLearning.Several.Fisher.restricted`

### D128 · One experiment specified in advance

**Lean** · Lines 2591–2596

Decompose the specified Fisher matrix into r independent columns. A uniform recorded draw gives the comparison for all directions, including correlated parameters.

- `PaperAuditSeveralRank.lean` · `QuantumLearning.Several.Fisher.retain`
- `PaperAuditSeveralDimension.lean` · `QuantumLearning.Several.Fisher.null_of_rank`, `QuantumLearning.Several.Fisher.parameters`
- `PaperAuditSeveralMatrix.lean` · `QuantumLearning.Several.Fisher.nonnegative`, `QuantumLearning.Several.Fisher.matrix_bound`, `QuantumLearning.Several.Fisher.represented`
- `PaperAuditSeveralScore.lean` · `QuantumLearning.Several.Fisher.decompose`, `QuantumLearning.Several.Fisher.row`, `QuantumLearning.Several.Fisher.direction`, `QuantumLearning.Several.Fisher.score_joint`
- `PaperAuditSeveralMixture.lean` · `QuantumLearning.Several.Fisher.lottery`, `QuantumLearning.Several.Fisher.slopes`, `QuantumLearning.Several.Fisher.design`, `QuantumLearning.Several.Fisher.draw`, `QuantumLearning.Several.Fisher.whole`

### D129 · One experiment for all directions

**Lean** · Lines 2598–2623

A finite table chosen before the direction and the competing measurement preserves a fraction 1/(9p) of the information for p parameters. One draw uses one sequence.

- `PaperAuditSeveralCompact.lean` · `QuantumLearning.Several.Fisher.reconstruct`, `QuantumLearning.Several.Fisher.compact`
- `PaperAuditSeveralCover.lean` · `QuantumLearning.Several.Fisher.covering`
- `PaperAuditSeveralExchange.lean` · `QuantumLearning.Several.Fisher.uniform_row`, `QuantumLearning.Several.Fisher.uniform_rows`
- `PaperAuditSeveralEnvelope.lean` · `QuantumLearning.Several.Fisher.at_most_parameters`, `QuantumLearning.Several.Fisher.touches`, `QuantumLearning.Several.Fisher.flat`
- `PaperAuditSeveralMaximum.lean` · `QuantumLearning.Several.Fisher.toss_estimate`, `QuantumLearning.Several.Fisher.greatest`
- `PaperAuditSeveralUniversal.lean` · `QuantumLearning.Several.Fisher.implement`, `QuantumLearning.Several.Fisher.universal`
- `PaperAuditSeveralAll.lean` · `QuantumLearning.Several.Fisher.experiment`, `QuantumLearning.Several.Fisher.every_direction`
- `PaperAuditSeveralDimension.lean` · `QuantumLearning.Several.Fisher.null_of_rank`, `QuantumLearning.Several.Fisher.parameters`
- `PaperAuditSeveralCoin.lean` · `QuantumLearning.Several.Fisher.toss_zero`, `QuantumLearning.Several.Fisher.toss_line`, `QuantumLearning.Several.Fisher.toss_value`, `QuantumLearning.Several.Fisher.toss_axes`
- `PaperAuditSeveralForm.lean` · `QuantumLearning.Several.Fisher.projected`, `QuantumLearning.Several.Fisher.cancel`, `QuantumLearning.Several.Fisher.compare`
- `PaperAuditSeveralPrograms.lean` · `QuantumLearning.Several.Fisher.design_all`
- `PaperAuditSeveralSpanning.lean` · `QuantumLearning.Several.Fisher.separates`, `QuantumLearning.Several.Fisher.restricted`

### D130 · What part of the loss is due to memory?

**Lean** · Lines 2625–2628

A single choice of sensor can cost a factor p even with unlimited memory. A separate unitary model shows that keeping only a qubit can itself cost a factor approaching r.

- `PaperAuditSeveralBit.lean` · `QuantumLearning.Several.Fisher.bit_diag`, `QuantumLearning.Several.Fisher.bit_proc`, `QuantumLearning.Several.Fisher.bit_trace`, `QuantumLearning.Several.Fisher.classicalBit_traceless`, `QuantumLearning.Several.Fisher.source_proc`
- `PaperAuditSeveralCeiling.lean` · `QuantumLearning.Several.Fisher.sensor_law`, `QuantumLearning.Several.Fisher.budget`, `QuantumLearning.Several.Fisher.ceiling`
- `PaperAuditSeveralInspect.lean` · `QuantumLearning.Several.Fisher.inspect_worth`, `QuantumLearning.Several.Fisher.inspect_axis`, `QuantumLearning.Several.Fisher.expert`, `QuantumLearning.Several.Fisher.balanced`
- `PaperAuditSeveralMeasure.lean` · `QuantumLearning.Several.Fisher.bit_read`, `QuantumLearning.Several.Fisher.inspection`, `QuantumLearning.Several.Fisher.inspect_law`
- `PaperAuditSeveralSensor.lean` · `QuantumLearning.Several.Fisher.one_tensor`, `QuantumLearning.Several.Fisher.effect_law`, `QuantumLearning.Several.Fisher.effect_sign`
- `PaperAuditSeveralSharp.lean` · `QuantumLearning.Several.Fisher.sharp`
- `PaperAuditSeveralLimit.lean` · `QuantumLearning.Several.Fisher.limit_share`, `QuantumLearning.Several.Fisher.qubit_limit`, `QuantumLearning.Several.Fisher.joint_obstruction`
- `PaperAuditSeveralRegister.lean` · `QuantumLearning.Several.Fisher.exact_loss`

### D131 · Selecting by sums of weights

**Guide** · Lines 2630–2630

The multiplicative search and the count of optimization calls.

- `WordSelectionQueryCount.lean` · `QuantumLearning.WordSelection.call_numbers`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.scheduled_estimation`

### D132 · Proof of Theorem \refth:select

**Lean** · Lines 2632–2633

The two possible responses of the multiplicative search preserve the bracket and include the zero case.

- `WordSelectionBisection.lean` · `QuantumLearning.WordSelection.factor_succ`, `QuantumLearning.WordSelection.Scheme.retain`
- `WordSelectionRatio.lean` · `QuantumLearning.WordSelection.Scheme.solve`
- `WordSelectionScheduling.lean` · `QuantumLearning.WordSelection.Local.compare`
- `WordSelectionScheduleBound.lean` · `QuantumLearning.WordSelection.Local.guarantee`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.scheduled_estimation`

### D133 · Discrimination

**Lean** · Lines 2635–2654

The directed contrasts, angular net and optimizer give the claimed discrimination guarantee.

- `WordSelectionDirected.lean` · `QuantumLearning.WordSelection.directed`
- `WordSelectionAngular.lean` · `QuantumLearning.WordSelection.angular`, `QuantumLearning.WordSelection.limit`
- `WordSelectionBinary.lean` · `QuantumLearning.WordSelection.binary_choice`, `QuantumLearning.WordSelection.binary_sixth`
- `WordSelectionBinaryNetwork.lean` · `QuantumLearning.WordSelection.binary_physical`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.scheduled_estimation`

### D134 · A fifth with a certified approximation ratio

**Lean** · Lines 2656–2683

A bounded search uses 32 directions. For up to a million slots, 512 optimizations suffice with exact selection or a certified fraction of 0.9. The guaranteed binary advantage is at least α/5 of the optimum.

- `ListScale.lean` · `QuantumLearning.FifthSearch.mag_step`, `QuantumLearning.FifthSearch.mag_sufficient`, `QuantumLearning.FifthSearch.worth_test`, `QuantumLearning.FifthSearch.bisect`
- `ListQueries.lean` · `QuantumLearning.FifthSearch.solve_price`, `QuantumLearning.FifthSearch.queries`, `QuantumLearning.FifthSearch.total`, `QuantumLearning.FifthSearch.starting_scale`, `QuantumLearning.FifthSearch.million_count`
- `ListMenu.lean` · `QuantumLearning.FifthSearch.legal`, `QuantumLearning.FifthSearch.score`, `QuantumLearning.FifthSearch.returned_bound`
- `ListFee.lean` · `QuantumLearning.FifthSearch.fee_pos`, `QuantumLearning.FifthSearch.full`, `QuantumLearning.FifthSearch.available`, `QuantumLearning.FifthSearch.ratio_eq`
- `ListDirections.lean` · `QuantumLearning.FifthSearch.grid_witness`
- `ListWinner.lean` · `QuantumLearning.FifthSearch.best_score`, `QuantumLearning.FifthSearch.search_price`, `QuantumLearning.FifthSearch.search_target`
- `ListExact.lean` · `QuantumLearning.FifthSearch.choice_one`, `QuantumLearning.FifthSearch.exact_search`
- `ListTime.lean` · `QuantumLearning.FifthSearch.loss_price`, `QuantumLearning.FifthSearch.time_ok`
- `ListVisibility.lean` · `QuantumLearning.FifthSearch.small_sine`, `QuantumLearning.FifthSearch.reduced_visibility`
- `ListMeasured.lean` · `QuantumLearning.FifthSearch.scaled_gap`, `QuantumLearning.FifthSearch.adjust_price`, `QuantumLearning.FifthSearch.measured`
- `ListCertificate.lean` · `QuantumLearning.FifthSearch.nonnegative_score`, `QuantumLearning.FifthSearch.implement_mark`, `QuantumLearning.FifthSearch.mark_bounds`
- `ListPhysical.lean` · `QuantumLearning.FifthSearch.scale_search`, `QuantumLearning.FifthSearch.broad_range`
- `ListCalls.lean` · `QuantumLearning.FifthSearch.cache_value`, `QuantumLearning.FifthSearch.cached_trace`, `QuantumLearning.FifthSearch.all_queries`
- `ListExamples.lean` · `QuantumLearning.FifthSearch.batch_count`, `QuantumLearning.FifthSearch.selection_bound`, `QuantumLearning.FifthSearch.fractions`, `QuantumLearning.FifthSearch.examples`

### D135 · Estimation

**Lean** · Lines 2685–2705

The phase weights, initial estimate, successive scales and information bound give an explicit receiver.

- `WordSelectionInitialize.lean` · `QuantumLearning.WordSelection.warm`
- `WordSelectionSteps.lean` · `QuantumLearning.WordSelection.stretch_steps`
- `WordSelectionLocate.lean` · `QuantumLearning.WordSelection.choose_scale`
- `WordSelectionContour.lean` · `QuantumLearning.WordSelection.scaled_information`
- `WordSelectionFisher.lean` · `QuantumLearning.WordSelection.fisher_tenth`
- `WordSelectionFisherNetwork.lean` · `QuantumLearning.WordSelection.estimated`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.scheduled_estimation`
- `PaperAuditNineCosts.lean` · `QuantumLearning.Nine.price_fixed`, `QuantumLearning.Nine.costs_nonneg`, `QuantumLearning.Nine.low_cost`
- `PaperAuditNineSlack.lean` · `QuantumLearning.Nine.bounded_products`, `QuantumLearning.Nine.scheduling_slack`, `QuantumLearning.Nine.bounded_information`
- `PaperAuditNineCap.lean` · `QuantumLearning.Nine.cap_nine`
- `PaperAuditNineAnswer.lean` · `QuantumLearning.Nine.new_answer`
- `PaperAuditNineSearch.lean` · `QuantumLearning.Nine.score_nine`, `QuantumLearning.Nine.selected_nine`, `QuantumLearning.Nine.fisher_ninth`
- `PaperAuditNineSchedule.lean` · `QuantumLearning.RepeatedReadout.scheduled_ninth`
- `PaperAuditNineCircuit.lean` · `QuantumLearning.WordSelection.estimated_ninth`

### D136 · Computing the weights

**Lean** · Lines 2707–2714

The local matrix programs, minimum base cost and total number of oracle calls.

- `WordSelectionSchur.lean` · `QuantumLearning.WordSelection.charge_iff`
- `WordSelectionProgram.lean` · `QuantumLearning.WordSelection.program_iff`, `QuantumLearning.WordSelection.weight_optimal`
- `WordSelectionBaseProgram.lean` · `QuantumLearning.WordSelection.base_minimum`
- `WordSelectionQueryCount.lean` · `QuantumLearning.WordSelection.call_numbers`
- `WordSelectionMillion.lean` · `QuantumLearning.WordSelection.million`
- `PaperAuditQDesign.lean` · `QuantumLearning.RepeatedReadout.curve_exists`, `QuantumLearning.RepeatedReadout.measured_eq`, `QuantumLearning.RepeatedReadout.product_frozen`, `QuantumLearning.RepeatedReadout.parity_frozen`, `QuantumLearning.RepeatedReadout.design_frozen`
- `PaperAuditQChoice.lean` · `QuantumLearning.RepeatedReadout.scheduled_estimation`

### D137 · One experiment at every confidence

**Guide** · Lines 2716–2716

The proof starts with a single fixed experiment and permits arbitrary repetition counts.

- `WordDistanceConfidence.lean` · `QuantumLearning.WordDistance.every_confidence`

### D138 · Proof of Theorem \refth:repeat

**Lean** · Lines 2718–2726

The squared Hellinger objective, admissible distributions and optimization over fixed records.

- `WordDistanceHellinger.lean` · `QuantumLearning.WordDistance.dist_range`
- `WordDistanceData.lean` · `QuantumLearning.WordDistance.sample_law`
- `WordDistanceMenu.lean` · `QuantumLearning.WordDistance.Available.exists_record`
- `WordDistanceHundred.lean` · `QuantumLearning.WordDistance.best_spec`
- `PaperAuditQRepeat.lean` · `QuantumLearning.RepeatedReadout.fixed_confidence`, `QuantumLearning.RepeatedReadout.local_law`, `QuantumLearning.RepeatedReadout.bit_law`, `QuantumLearning.RepeatedReadout.implement`

### D139 · Independent measurements

**Lean** · Lines 2728–2737

Information from individual records controls the Hellinger loss of the product.

- `WordDistanceProduct.lean` · `QuantumLearning.WordDistance.factor`, `QuantumLearning.WordDistance.loss_sum`
- `WordDistanceSites.lean` · `QuantumLearning.WordDistance.fixed_local`
- `WordDistanceScalar.lean` · `QuantumLearning.WordDistance.local_bound`
- `PaperAuditQRepeat.lean` · `QuantumLearning.RepeatedReadout.fixed_confidence`, `QuantumLearning.RepeatedReadout.local_law`, `QuantumLearning.RepeatedReadout.bit_law`, `QuantumLearning.RepeatedReadout.implement`

### D140 · The coherent measurement

**Lean** · Lines 2739–2765

The single coherent design controls the accumulated phase, including small contrasts.

- `WordDistanceAngles.lean` · `QuantumLearning.WordDistance.product_lower_all`
- `WordDistanceOffset.lean` · `QuantumLearning.WordDistance.directed`
- `WordDistanceSlope.lean` · `QuantumLearning.WordDistance.small_constant`
- `WordDistancePhase.lean` · `QuantumLearning.WordDistance.Gap.phase`
- `WordDistanceCoherent.lean` · `QuantumLearning.WordDistance.fixed_phase`
- `PaperAuditQRepeat.lean` · `QuantumLearning.RepeatedReadout.fixed_confidence`, `QuantumLearning.RepeatedReadout.local_law`, `QuantumLearning.RepeatedReadout.bit_law`, `QuantumLearning.RepeatedReadout.implement`

### D141 · Returning to the original hypotheses

**Lean** · Lines 2767–2774

The path back to the two endpoints has bounded length after the separate endpoint changes of variable.

- `WordDistanceLength.lean` · `QuantumLearning.WordDistance.Speed.total`
- `WordDistanceIntegrate.lean` · `QuantumLearning.WordDistance.PathBound.length`, `QuantumLearning.WordDistance.PathBound.chord`
- `WordDistanceBound.lean` · `QuantumLearning.WordDistance.bounded`
- `WordDistanceHundred.lean` · `QuantumLearning.WordDistance.hundred`
- `PaperAuditQRepeat.lean` · `QuantumLearning.RepeatedReadout.fixed_confidence`, `QuantumLearning.RepeatedReadout.local_law`, `QuantumLearning.RepeatedReadout.bit_law`, `QuantumLearning.RepeatedReadout.implement`

### D142 · Repetition and decision

**Lean** · Lines 2776–2790

Adaptive Hellinger composition, independent repetition and a classical terminal decision prove the finite-error claim.

- `WordDistanceTree.lean` · `QuantumLearning.WordDistance.Record.follow_h`
- `WordDistanceRounds.lean` · `QuantumLearning.WordDistance.Record.copies_h`, `QuantumLearning.WordDistance.Run.bound`
- `WordDistanceRepeat.lean` · `QuantumLearning.WordDistance.repeat_guarantee`
- `WordDistanceDecision.lean` · `QuantumLearning.WordDistance.Record.best_rule`
- `WordDistanceAmplify.lean` · `QuantumLearning.WordDistance.amplify`
- `WordDistanceCost.lean` · `QuantumLearning.WordDistance.cost`
- `WordDistanceConfidence.lean` · `QuantumLearning.WordDistance.every_confidence`

### D143 · Parallel simulation of two unitary assignments

**Guide** · Lines 2792–2792

The two-assignment simulation uses a single input and a readout tailored to the desired experiment.

- `WordSpectralFamilyOutput.lean` · `QuantumLearning.WordSpectral.two_assignments`

### D144 · A bound on two values of a vector polynomial

**Lean** · Lines 2794–2809

Uniqueness of the finite exponential sum, kernel factorization by increments and the endpoint inequality.

- `WordSpectralEliminate.lean` · `QuantumLearning.WordSpectral.eliminate`, `QuantumLearning.WordSpectral.constant_sum`
- `WordSpectralPacket.lean` · `QuantumLearning.WordSpectral.functional`
- `WordSpectralMinimum.lean` · `QuantumLearning.WordSpectral.PositiveSums.weight`
- `WordSpectralChord.lean` · `QuantumLearning.WordSpectral.chord`
- `WordSpectralOverlap.lean` · `QuantumLearning.WordSpectral.endpoint`

### D145 · What any experiment can return

**Lean** · Lines 2811–2820

The frequency support along the connecting unitary path limits the endpoint angle. In the repeated case normalization is only required on identical unitaries.

- `WordSpectralOrientation.lean` · `QuantumLearning.WordSpectral.short_arc`
- `WordSpectralLine.lean` · `QuantumLearning.WordSpectral.along_band`
- `WordSpectralTraverse.lean` · `QuantumLearning.WordSpectral.Pair.traverse`
- `WordSpectralResponse.lean` · `QuantumLearning.WordSpectral.Normalized.upper`
- `WordSpectralIdentical.lean` · `QuantumLearning.WordSpectral.OnUnits.compare`
- `WordSpectralRepetition.lean` · `QuantumLearning.WordSpectral.on_units`

### D146 · A parallel input

**Lean** · Lines 2822–2825

Convex weights on the product spectrum give the centered overlap and a parallel pure state even when the half-circle threshold is crossed.

- `WordSpectralHull.lean` · `QuantumLearning.WordSpectral.hullProduct`
- `WordSpectralDistribution.lean` · `QuantumLearning.WordSpectral.cosine_mem`, `QuantumLearning.WordSpectral.distribution`
- `WordSpectralPair.lean` · `QuantumLearning.WordSpectral.choosePair`
- `WordSpectralParallel.lean` · `QuantumLearning.WordSpectral.attain`
- `WordSpectralOneInput.lean` · `QuantumLearning.WordSpectral.Pair.characterization`

### D147 · The final operation

**Lean** · Lines 2827–2828

Equalize the Gram matrix with a residual qubit, apply one isometry and reduce the resulting quantum registers.

- `WordSpectralIsometry.lean` · `QuantumLearning.WordSpectral.simulate`
- `WordSpectralReadout.lean` · `QuantumLearning.WordSpectral.readout`
- `WordSpectralQuantum.lean` · `QuantumLearning.WordSpectral.Universal.quantum`
- `WordSpectralTwo.lean` · `QuantumLearning.WordSpectral.two_unitaries`
- `WordSpectralFamilyOutput.lean` · `QuantumLearning.WordSpectral.two_assignments`

### D148 · A pair of calls to a three-level system

**Guide** · Lines 2830–2830

The proof gives the sequential converse, an attaining readout and a general tester.

- `GateTetraSeparation.lean` · `QuantumLearning.GateTetra.separation`

### D149 · The missing overlap

**Lean** · Lines 2832–2857

Discarding the second output moves the gate across the inner product. The two weights give the sharp sequential ceiling.

- `GateTetraChain.lean` · `QuantumLearning.GateTetra.chain_order`, `QuantumLearning.GateTetra.chain_normal`
- `GateTetraOrder.lean` · `QuantumLearning.GateTetra.Ordered.cross`
- `GateTetraLower.lean` · `QuantumLearning.GateTetra.ordered_lower`
- `GateTetraUpper.lean` · `QuantumLearning.GateTetra.weighted`
- `GateTetraValue.lean` · `QuantumLearning.GateTetra.success_bound`
- `GateTetraCircuit.lean` · `QuantumLearning.GateTetra.circuit_bound`

### D150 · Attaining the bound

**Lean** · Lines 2859–2865

A normalized two-qutrit input, unitary memory operation and complete readout attain the upper bound inside the stated rational interval.

- `GateTetraBell.lean` · `QuantumLearning.GateTetra.step_unitary`, `QuantumLearning.GateTetra.bell_norm`
- `GateTetraOutput.lean` · `QuantumLearning.GateTetra.output`
- `GateTetraCenter.lean` · `QuantumLearning.GateTetra.column_inner`
- `GateTetraFrame.lean` · `QuantumLearning.GateTetra.orthogonal`, `QuantumLearning.GateTetra.overlap`
- `GateTetraOptimal.lean` · `QuantumLearning.GateTetra.attained`
- `GateTetraValue.lean` · `QuantumLearning.GateTetra.error_bounds`

### D151 · A positive tester

**Lean** · Lines 2867–2911

The two printed blocks give the integer matrix. The kernel checks positivity by exact factorization. The independent integer program uses symmetric elimination to check all 81 pivots.

- `GateTetraBlocks.lean` · `QuantumLearning.GateTetra.table_exact`
- `GateTetraStrict.lean` · `QuantumLearning.GateTetra.strict_positive`
- `GateTetraNormalize.lean` · `QuantumLearning.GateTetra.normalized_W`
- `GateTetraPair.lean` · `QuantumLearning.GateTetra.pair_exact`
- `GateTetraGram.lean` · `QuantumLearning.GateTetra.gram`
- `GateTetraEffects.lean` · `QuantumLearning.GateTetra.total`, `QuantumLearning.GateTetra.classified`
- `GateTetraJoint.lean` · `QuantumLearning.GateTetra.admissible`, `QuantumLearning.GateTetra.perfect`

### D152 · Independent rotations with and without faults

**Guide** · Lines 2913–2913

Proof of the list result.

### D153 · A process with two turns

**Lean** · Lines 2915–2937

Positive normalized duals and physical two-turn devices, including the restoration of the earlier marginal.

- `GateTetraBipolar.lean` · `QuantumLearning.GateTetra.deterministic_of_tests`
- `GateTetraTimes.lean` · `QuantumLearning.GateTetra.pair_causal`
- `GateTetraPhysical.lean` · `QuantumLearning.GateTetra.physical`
- `GateTetraMatching.lean` · `QuantumLearning.GateTetra.matching_earlier`
- `GateTetraEquivalence.lean` · `QuantumLearning.GateTetra.memory_iff`, `QuantumLearning.GateTetra.memory_realization`

### D154 · The list

**Lean** · Lines 2939–2945

Every laboratory decision tree induces a valid tester. Preparing two qutrits, using both calls, measuring and resetting constructs the product record for any assignment. This realizes the maximum over physical circuits of every length.

- `GateTetraMajorant.lean` · `QuantumLearning.GateTetra.book_dominates`
- `GateTetraCharge.lean` · `QuantumLearning.GateTetra.price_all`
- `GateTetraOffer.lean` · `QuantumLearning.GateTetra.guess_bound`
- `GateTetraList.lean` · `QuantumLearning.GateTetra.upper_list`
- `GateTetraRetrieval.lean` · `QuantumLearning.GateTetra.sharp_list`, `QuantumLearning.GateTetra.perfect_list`
- `GateTetraHalfCheck.lean` · `QuantumLearning.GateTetra.before_half`, `QuantumLearning.GateTetra.after_half`
- `GateTetraAccuracy.lean` · `QuantumLearning.GateTetra.crossing`
- `GateTetraHistory.lean` · `QuantumLearning.GateTetra.preceding_exists`
- `GateTetraLadder.lean` · `QuantumLearning.GateTetra.next_call`
- `GateTetraWire.lean` · `QuantumLearning.GateTetra.through_port`
- `GateTetraBundle.lean` · `QuantumLearning.GateTetra.marginal_wire`
- `GateTetraMass.lean` · `QuantumLearning.GateTetra.mass_after`, `QuantumLearning.GateTetra.mass_split`
- `GateTetraBranching.lean` · `QuantumLearning.GateTetra.branch_positive`, `QuantumLearning.GateTetra.branch_mass`
- `GateTetraInterleave.lean` · `QuantumLearning.GateTetra.all_orders`, `QuantumLearning.GateTetra.circuit_score`, `QuantumLearning.GateTetra.circuit_rate`, `QuantumLearning.GateTetra.circuit_million`
- `GateTetraPadding.lean` · `QuantumLearning.GateTetra.spare`
- `GateTetraSlot.lean` · `QuantumLearning.GateTetra.place_slot`
- `GateTetraAction.lean` · `QuantumLearning.GateTetra.slot_run`
- `GateTetraLive.lean` · `QuantumLearning.GateTetra.can_stop`
- `GateTetraLab.lean` · `QuantumLearning.GateTetra.lab_rule`
- `GateTetraProtocol.lean` · `QuantumLearning.GateTetra.lab_tester`, `QuantumLearning.GateTetra.lab_law`
- `GateTetraReading.lean` · `QuantumLearning.GateTetra.recorded_circuit`, `QuantumLearning.GateTetra.recorded_faults`, `QuantumLearning.GateTetra.recorded_million`
- `GateTetraEncoding.lean` · `QuantumLearning.GateTetra.bell_column_unit`, `QuantumLearning.GateTetra.first_action`, `QuantumLearning.GateTetra.channel_scale`, `QuantumLearning.GateTetra.two_steps`
- `GateTetraThrough.lean` · `QuantumLearning.GateTetra.first_wire`, `QuantumLearning.GateTetra.last_wire`, `QuantumLearning.GateTetra.second_action`, `QuantumLearning.GateTetra.output_run`
- `GateTetraReadout.lean` · `QuantumLearning.GateTetra.readers_effect`, `QuantumLearning.GateTetra.all_readers`, `QuantumLearning.GateTetra.row_value`, `QuantumLearning.GateTetra.next_weight`
- `GateTetraReaderBlock.lean` · `QuantumLearning.GateTetra.lab_isometry`, `QuantumLearning.GateTetra.still_fresh`, `QuantumLearning.GateTetra.read_one`
- `GateTetraReaderWeight.lean` · `QuantumLearning.GateTetra.remaining_empty`, `QuantumLearning.GateTetra.record_update`, `QuantumLearning.GateTetra.collect_one`
- `GateTetraReaderLaw.lean` · `QuantumLearning.GateTetra.reader_probability`, `QuantumLearning.GateTetra.reader_score`, `QuantumLearning.GateTetra.reader_positive`, `QuantumLearning.GateTetra.reader_exact`
- `GateTetraReaderPanel.lean` · `QuantumLearning.GateTetra.read_subset`, `QuantumLearning.GateTetra.read_list`, `QuantumLearning.GateTetra.physical_list_optimum`
- `ParityGateBasis.lean` · `QuantumLearning.SwitchParity.tau_square`, `QuantumLearning.SwitchParity.tau_real`, `QuantumLearning.SwitchParity.gate_products`, `QuantumLearning.SwitchParity.gate_stars`, `QuantumLearning.SwitchParity.p_q`, `QuantumLearning.SwitchParity.unitary`, `QuantumLearning.SwitchParity.commutation`
- `ParityGateDyad.lean` · `QuantumLearning.SwitchParity.cross_apply`, `QuantumLearning.SwitchParity.pure_pos`, `QuantumLearning.SwitchParity.add_outer`, `QuantumLearning.SwitchParity.sub_outer`, `QuantumLearning.SwitchParity.polarization`, `QuantumLearning.SwitchParity.pq_components`, `QuantumLearning.SwitchParity.pq_dyads`
- `ParityGateSigned.lean` · `QuantumLearning.SwitchParity.signed_table`, `QuantumLearning.SwitchParity.signed_dyads`, `QuantumLearning.SwitchParity.exchange`, `QuantumLearning.SwitchParity.oppositeNames`
- `ParityGateTrace.lean` · `QuantumLearning.SwitchParity.read_history`
- `ParityGateLadder.lean` · `QuantumLearning.SwitchParity.logbook_empty`, `QuantumLearning.SwitchParity.logbook_full`, `QuantumLearning.SwitchParity.next_call`
- `ParityGateWire.lean` · `QuantumLearning.SwitchParity.pull_both`, `QuantumLearning.SwitchParity.through_port`, `QuantumLearning.SwitchParity.lane_connect`
- `ParityGateBundle.lean` · `QuantumLearning.SwitchParity.through_two`, `QuantumLearning.SwitchParity.marginal_wire`
- `ParityGateMass.lean` · `QuantumLearning.SwitchParity.mass_pair`, `QuantumLearning.SwitchParity.mass_lanes`, `QuantumLearning.SwitchParity.mass_after`, `QuantumLearning.SwitchParity.mass_split`
- `ParityGateBlock.lean` · `QuantumLearning.SwitchParity.one_block`, `QuantumLearning.SwitchParity.price_pos`, `QuantumLearning.SwitchParity.factors`, `QuantumLearning.SwitchParity.block_pos`
- `ParityGateSandwich.lean` · `QuantumLearning.SwitchParity.plus_formula`, `QuantumLearning.SwitchParity.minus_formula`, `QuantumLearning.SwitchParity.nnscale`, `QuantumLearning.SwitchParity.eighth`, `QuantumLearning.SwitchParity.upper_plus`, `QuantumLearning.SwitchParity.upper_minus`, `QuantumLearning.SwitchParity.upper_pos`
- `ParityGateMarginals.lean` · `QuantumLearning.SwitchParity.first_cross`, `QuantumLearning.SwitchParity.next_cross`, `QuantumLearning.SwitchParity.one_swap`, `QuantumLearning.SwitchParity.single_gate`, `QuantumLearning.SwitchParity.channel_trace`, `QuantumLearning.SwitchParity.labelled_trace`
- `ParityGatePrice.lean` · `QuantumLearning.SwitchParity.cost_first`, `QuantumLearning.SwitchParity.cost_second`, `QuantumLearning.SwitchParity.upper_trace`
- `ParityGateBranch.lean` · `QuantumLearning.SwitchParity.branch_positive`, `QuantumLearning.SwitchParity.mass_start`
- `ParityGateSelection.lean` · `QuantumLearning.SwitchParity.unchanged_past`, `QuantumLearning.SwitchParity.branch_mass`, `QuantumLearning.SwitchParity.adaptive_mass`
- `ParityGateSlot.lean` · `QuantumLearning.SwitchParity.entry_step`, `QuantumLearning.SwitchParity.place_slot`
- `ParityGateTensor.lean` · `QuantumLearning.SwitchParity.abs_bit`, `QuantumLearning.SwitchParity.part_pos`, `QuantumLearning.SwitchParity.parts`, `QuantumLearning.SwitchParity.contrast_parts`, `QuantumLearning.SwitchParity.sum_rp`, `QuantumLearning.SwitchParity.tensor_sum`, `QuantumLearning.SwitchParity.tensor_score`, `QuantumLearning.SwitchParity.tensor_sandwich`
- `ParityGateAction.lean` · `QuantumLearning.SwitchParity.lanes_image`, `QuantumLearning.SwitchParity.insert_amplitude`, `QuantumLearning.SwitchParity.slot_run`
- `ParityGateDistribution.lean` · `QuantumLearning.SwitchParity.orient_involutive`, `QuantumLearning.SwitchParity.orient_sign`, `QuantumLearning.SwitchParity.pair_price`, `QuantumLearning.SwitchParity.abs_truth`, `QuantumLearning.SwitchParity.ensemble_score`, `QuantumLearning.SwitchParity.input_law`
- `ParityGateSpare.lean` · `QuantumLearning.SwitchParity.less_after`, `QuantumLearning.SwitchParity.extra_unit`, `QuantumLearning.SwitchParity.spare`
- `ParityGateAccuracy.lean` · `QuantumLearning.SwitchParity.gain_formula`, `QuantumLearning.SwitchParity.hit`, `QuantumLearning.SwitchParity.scale`, `QuantumLearning.SwitchParity.twice_success`, `QuantumLearning.SwitchParity.gain_bound`, `QuantumLearning.SwitchParity.success_bound`
- `ParityGateInputs.lean` · `QuantumLearning.SwitchParity.pair_choi`, `QuantumLearning.SwitchParity.slot_inputs`, `QuantumLearning.SwitchParity.slot_equal`, `QuantumLearning.SwitchParity.past_states`, `QuantumLearning.SwitchParity.accounting`, `QuantumLearning.SwitchParity.at_control`
- `ParityGateFigures.lean` · `QuantumLearning.SwitchParity.price_bounds`, `QuantumLearning.SwitchParity.forty`, `QuantumLearning.SwitchParity.two_hundred`
- `ParityGateRecord.lean` · `QuantumLearning.SwitchParity.can_stop`
- `ParityGateSwitch.lean` · `QuantumLearning.SwitchParity.branch_unit`, `QuantumLearning.SwitchParity.branch_sign`, `QuantumLearning.SwitchParity.arms_sign`, `QuantumLearning.SwitchParity.arms_unit`, `QuantumLearning.SwitchParity.switch_amplitude`, `QuantumLearning.SwitchParity.switch_exact`, `QuantumLearning.SwitchParity.switch_no_error`
- `ParityGateLab.lean` · `QuantumLearning.SwitchParity.lab_rule`, `QuantumLearning.SwitchParity.initial_bulk`, `QuantumLearning.SwitchParity.lab_tester`
- `ParityGateProtocol.lean` · `QuantumLearning.SwitchParity.circuit_statistics`, `QuantumLearning.SwitchParity.circuit_upper`, `QuantumLearning.SwitchParity.every_forty`
- `ParityGateColumns.lean` · `QuantumLearning.SwitchParity.after_map`, `QuantumLearning.SwitchParity.applyGate_val`, `QuantumLearning.SwitchParity.after_gate`, `QuantumLearning.SwitchParity.mark_scalar`
- `ParityGateBell.lean` · `QuantumLearning.SwitchParity.tau_self`, `QuantumLearning.SwitchParity.bell_complete`, `QuantumLearning.SwitchParity.bell_ortho`, `QuantumLearning.SwitchParity.bell_start`, `QuantumLearning.SwitchParity.first_action`, `QuantumLearning.SwitchParity.mul_unitCol`, `QuantumLearning.SwitchParity.bell_coordinate`
- `ParityGateRoutine.lean` · `QuantumLearning.SwitchParity.one_map`, `QuantumLearning.SwitchParity.forward`, `QuantumLearning.SwitchParity.coin_first`, `QuantumLearning.SwitchParity.coin_second`, `QuantumLearning.SwitchParity.run_pair`
- `ParityGateRepeat.lean` · `QuantumLearning.SwitchParity.mix_sign`, `QuantumLearning.SwitchParity.sum_mean`, `QuantumLearning.SwitchParity.final_mean`, `QuantumLearning.SwitchParity.repeat_pairs`
- `ParityGateFlags.lean` · `QuantumLearning.SwitchParity.decoder_unit`, `QuantumLearning.SwitchParity.decoder_complete`, `QuantumLearning.SwitchParity.decoder_col`, `QuantumLearning.SwitchParity.payload_gate`, `QuantumLearning.SwitchParity.payload_negative`
- `ParityGateAchieve.lean` · `QuantumLearning.SwitchParity.result_sign`, `QuantumLearning.SwitchParity.product_win`, `QuantumLearning.SwitchParity.achieve`
- `ParityGateMix.lean` · `QuantumLearning.SwitchParity.column_dot`, `QuantumLearning.SwitchParity.lay_eval`, `QuantumLearning.SwitchParity.lay_iso`, `QuantumLearning.SwitchParity.mix_unit`, `QuantumLearning.SwitchParity.bridge_iso`, `QuantumLearning.SwitchParity.bridge_col`
- `ParityGateProjectors.lean` · `QuantumLearning.SwitchParity.proj_square`, `QuantumLearning.SwitchParity.rows_preserve`, `QuantumLearning.SwitchParity.rows_complete`, `QuantumLearning.SwitchParity.mark_expect`, `QuantumLearning.SwitchParity.rows_eval`, `QuantumLearning.SwitchParity.rows_mean`
- `ParityGatePaths.lean` · `QuantumLearning.SwitchParity.read_payload`, `QuantumLearning.SwitchParity.out_I`, `QuantumLearning.SwitchParity.out_X`, `QuantumLearning.SwitchParity.out_Y`, `QuantumLearning.SwitchParity.out_Z`
- `ParityGateRoutes.lean` · `QuantumLearning.SwitchParity.read_I`, `QuantumLearning.SwitchParity.read_X`, `QuantumLearning.SwitchParity.read_Y`, `QuantumLearning.SwitchParity.read_Z`, `QuantumLearning.SwitchParity.out_XX`, `QuantumLearning.SwitchParity.out_YY`, `QuantumLearning.SwitchParity.out_XI`, `QuantumLearning.SwitchParity.out_IX`, `QuantumLearning.SwitchParity.out_XY`, `QuantumLearning.SwitchParity.out_YX`, `QuantumLearning.SwitchParity.out_YZ`, `QuantumLearning.SwitchParity.out_ZY`
- `ParityGatePolarize.lean` · `QuantumLearning.SwitchParity.out_mix1`, `QuantumLearning.SwitchParity.out_mix2`, `QuantumLearning.SwitchParity.P_linear`, `QuantumLearning.SwitchParity.Q_linear`, `QuantumLearning.SwitchParity.out_PQ`, `QuantumLearning.SwitchParity.out_QP`
- `ParityGatePlates.lean` · `QuantumLearning.SwitchParity.axis_left`, `QuantumLearning.SwitchParity.axis_right`, `QuantumLearning.SwitchParity.axis_other`, `QuantumLearning.SwitchParity.observable_square`
- `ParityGateAxis.lean` · `QuantumLearning.SwitchParity.observable_left`, `QuantumLearning.SwitchParity.observable_right`, `QuantumLearning.SwitchParity.observable_other`, `QuantumLearning.SwitchParity.observable_hermitian`, `QuantumLearning.SwitchParity.meter_hermitian`, `QuantumLearning.SwitchParity.meter_iso`
- `ParityGateOverlap.lean` · `QuantumLearning.SwitchParity.ol_add`, `QuantumLearning.SwitchParity.ol_sub`, `QuantumLearning.SwitchParity.ol_scale`, `QuantumLearning.SwitchParity.or_add`, `QuantumLearning.SwitchParity.or_sub`, `QuantumLearning.SwitchParity.or_scale`, `QuantumLearning.SwitchParity.or_neg`, `QuantumLearning.SwitchParity.overlap_basis`, `QuantumLearning.SwitchParity.on00`, `QuantumLearning.SwitchParity.on31`, `QuantumLearning.SwitchParity.on10`, `QuantumLearning.SwitchParity.on21`, `QuantumLearning.SwitchParity.on12`, `QuantumLearning.SwitchParity.on20`, `QuantumLearning.SwitchParity.on11`, `QuantumLearning.SwitchParity.on23`
- `ParityGateMeans.lean` · `QuantumLearning.SwitchParity.ol_neg`, `QuantumLearning.SwitchParity.expected_XX`, `QuantumLearning.SwitchParity.expected_YY`, `QuantumLearning.SwitchParity.expected_XI`, `QuantumLearning.SwitchParity.expected_IX`, `QuantumLearning.SwitchParity.expected_YZ`, `QuantumLearning.SwitchParity.expected_ZY`, `QuantumLearning.SwitchParity.expected_PQ`, `QuantumLearning.SwitchParity.expected_QP`
- `ParityGateCircuit.lean` · `QuantumLearning.SwitchParity.read_coordinates`, `QuantumLearning.SwitchParity.ordered_mean`
- `ParityGateSharp.lean` · `QuantumLearning.SwitchParity.ordered_table`, `QuantumLearning.SwitchParity.ordered_score`, `QuantumLearning.SwitchParity.ordered_attains`, `QuantumLearning.SwitchParity.optimal_ordered`, `QuantumLearning.SwitchParity.precise_gap`
- `ParityGateLaw.lean` · `QuantumLearning.SwitchParity.given_density`, `QuantumLearning.SwitchParity.uniform_mixture`, `QuantumLearning.SwitchParity.signs_cancel`, `QuantumLearning.SwitchParity.conditioning`, `QuantumLearning.SwitchParity.proper_marginal`, `QuantumLearning.SwitchParity.given_law`
- `ParityGateHidden.lean` · `QuantumLearning.SwitchParity.cylinder_product`, `QuantumLearning.SwitchParity.hidden_bit`, `QuantumLearning.SwitchParity.marginal_uniform`, `QuantumLearning.SwitchParity.correlated`
- `ParityGatePhase.lean` · `QuantumLearning.SwitchParity.phase_product`, `QuantumLearning.SwitchParity.phase_scale`, `QuantumLearning.SwitchParity.phase_invariant`
- `ParityGateAdvantage.lean` · `QuantumLearning.SwitchParity.one_pair`, `QuantumLearning.SwitchParity.pp_forty`, `QuantumLearning.SwitchParity.relative_bias`, `QuantumLearning.SwitchParity.edge_vanishes`, `QuantumLearning.SwitchParity.separation`
- `PaperAuditMReaderBinomial.lean` · `QuantumLearning.PaperAudit.Rotations.reader_pattern`, `QuantumLearning.PaperAudit.Rotations.reader_law`, `QuantumLearning.PaperAudit.Rotations.reader_cdf`, `QuantumLearning.PaperAudit.Rotations.reader_binomial`
- `PaperAuditQuotaMidpoint.lean` · `QuantumLearning.PaperAudit.Quota.mark_mean`, `QuantumLearning.PaperAudit.Quota.mark_identity`, `QuantumLearning.PaperAudit.Quota.spread`
- `PaperAuditQuotaSpread.lean` · `QuantumLearning.PaperAudit.Quota.mark_step`, `QuantumLearning.PaperAudit.Quota.mark_order`, `QuantumLearning.PaperAudit.Quota.mark_squared`, `QuantumLearning.PaperAudit.Quota.variance_contraction`
- `PaperAuditQuotaAtom.lean` · `QuantumLearning.PaperAudit.Quota.atom_bound`, `QuantumLearning.PaperAudit.Quota.atom_sqrt`
- `PaperAuditQuotaBinomial.lean` · `QuantumLearning.PaperAudit.Quota.mass_nonneg`, `QuantumLearning.PaperAudit.Quota.mass_total`, `QuantumLearning.PaperAudit.Quota.mass_lower`, `QuantumLearning.PaperAudit.Quota.mass_mean`, `QuantumLearning.PaperAudit.Quota.mass_variance`
- `PaperAuditQuotaMode.lean` · `QuantumLearning.PaperAudit.Quota.mass_pos`, `QuantumLearning.PaperAudit.Quota.adjacent`, `QuantumLearning.PaperAudit.Quota.mode`
- `PaperAuditQuotaDiscount.lean` · `QuantumLearning.PaperAudit.Quota.discount`, `QuantumLearning.PaperAudit.Quota.tilt_identity`
- `PaperAuditQuotaComparison.lean` · `QuantumLearning.PaperAudit.Quota.covered_mode`, `QuantumLearning.PaperAudit.Quota.comparison`
- `PaperAuditQuotaCircuit.lean` · `QuantumLearning.PaperAudit.Quota.charge_quota`, `QuantumLearning.PaperAudit.Quota.single_binomial_bound`, `QuantumLearning.PaperAudit.Quota.recorded_upper`
- `PaperAuditQuotaReader.lean` · `QuantumLearning.PaperAudit.Quota.all_quotas`, `QuantumLearning.PaperAudit.Quota.hundred_errors`, `QuantumLearning.PaperAudit.Quota.no_errors`
- `PaperAuditQuotaOrdered.lean` · `QuantumLearning.PaperAudit.Quota.ordered_quota`, `QuantumLearning.PaperAudit.Quota.separate_positive`, `QuantumLearning.PaperAudit.Quota.hundred_ratio`
- `PaperAuditMExponentFinite.lean` · `QuantumLearning.PaperAudit.Quota.continuous_divergence`, `QuantumLearning.PaperAudit.Quota.divergence_zero`, `QuantumLearning.PaperAudit.Quota.zero_quota`, `QuantumLearning.PaperAudit.Quota.quota_exponent_bounds`
- `PaperAuditMExponentLimit.lean` · `QuantumLearning.PaperAudit.Quota.exponent_limit`, `QuantumLearning.PaperAudit.Quota.floor_exponent`
- `PaperAuditMExponentSupremum.lean` · `QuantumLearning.PaperAudit.Quota.supremum_bounds`, `QuantumLearning.PaperAudit.Quota.supremum_exponent`
- `PaperAuditMExponentRotations.lean` · `QuantumLearning.PaperAudit.Quota.sequential_subset`, `QuantumLearning.PaperAudit.Quota.sequential_zero`, `QuantumLearning.PaperAudit.Quota.rotations_exponent`, `QuantumLearning.PaperAudit.Quota.reader_exponent`, `QuantumLearning.PaperAudit.Quota.sequential_exponent`, `QuantumLearning.PaperAudit.Quota.tester_exponent`

### D155 · A fixed fault rate

**Lean** · Lines 2947–2984

Both tests use the same noisy calls. The sequential circuit can interleave them and correlate its mistakes. For q = floor(n/10,000), the failure probability of the product tester is at most 0.246^(q+1) and the passing probability of every sequential circuit is at most 0.895^q. At one million devices the bounds improve to below 2 × 10⁻⁶² and 1 in 65,000 respectively.

- `GateTetraFault.lean` · `QuantumLearning.GateTetra.funded_bound`
- `GateTetraTilt.lean` · `QuantumLearning.GateTetra.weighted_decompose`
- `GateTetraExpected.lean` · `QuantumLearning.GateTetra.weighted_upper`
- `GateTetraBill.lean` · `QuantumLearning.GateTetra.cost_moment`
- `GateTetraStable.lean` · `QuantumLearning.GateTetra.effect_moment`
- `GateTetraChance.lean` · `QuantumLearning.GateTetra.ordinary_tail`, `QuantumLearning.GateTetra.perfect_tail`
- `GateTetraNoiseCheck.lean` · `QuantumLearning.GateTetra.noise_cap`, `QuantumLearning.GateTetra.noise_floor`
- `GateTetraAccuracy.lean` · `QuantumLearning.GateTetra.ordinary_accuracy`, `QuantumLearning.GateTetra.joint_accuracy`
- `GateTetraMillion.lean` · `QuantumLearning.GateTetra.independent_faults`, `QuantumLearning.GateTetra.million`
- `GateTetraReaderTolerance.lean` · `QuantumLearning.GateTetra.diluted_valid`, `QuantumLearning.GateTetra.smaller_faults`
- `GateTetraReaderBounds.lean` · `QuantumLearning.GateTetra.recorded_threshold`, `QuantumLearning.GateTetra.variable_rates`
- `PaperAuditRotationBounds.lean` · `QuantumLearning.PaperAudit.Rotations.pass_nonneg`, `QuantumLearning.PaperAudit.Rotations.pass_le`
- `PaperAuditRotationLimits.lean` · `QuantumLearning.PaperAudit.Rotations.limits`
- `PaperAuditRotationCircuit.lean` · `QuantumLearning.PaperAudit.Rotations.channel`, `QuantumLearning.PaperAudit.Rotations.whole_list`
- `PaperAuditRotationThreshold.lean` · `QuantumLearning.PaperAudit.Rotations.strict_tail`, `QuantumLearning.PaperAudit.Rotations.first_test`, `QuantumLearning.PaperAudit.Rotations.second_test`
- `PaperAuditRotationLengths.lean` · `QuantumLearning.PaperAudit.Rotations.div_large`, `QuantumLearning.PaperAudit.Rotations.all_lengths`
- `PaperAuditRotationEvery.lean` · `QuantumLearning.PaperAudit.Rotations.every_list`, `QuantumLearning.PaperAudit.Rotations.percent`
- `PaperAuditMDiscount.lean` · `QuantumLearning.PaperAudit.Rotations.lower_discount`, `QuantumLearning.PaperAudit.Rotations.upper_discount`, `QuantumLearning.PaperAudit.Rotations.million_discount`
- `PaperAuditQuotaNoise.lean` · `QuantumLearning.PaperAudit.Quota.sequential_bound`, `QuantumLearning.PaperAudit.Quota.tester_bound`
- `PaperAuditQuotaRates.lean` · `QuantumLearning.PaperAudit.Quota.all_lengths`, `QuantumLearning.PaperAudit.Quota.full_blocks`, `QuantumLearning.PaperAudit.Quota.circuit_rates`, `QuantumLearning.PaperAudit.Quota.million_calls`
- `PaperAuditQuotaInspect.lean` · `QuantumLearning.PaperAudit.Quota.tickets`, `QuantumLearning.PaperAudit.Quota.inspect`
- `PaperAuditQuotaSample.lean` · `QuantumLearning.PaperAudit.Quota.spot_power`, `QuantumLearning.PaperAudit.Quota.spot_bound`, `QuantumLearning.PaperAudit.Quota.spot_reader`, `QuantumLearning.PaperAudit.Quota.every_frequency`
- `PaperAuditProcessSlab.lean` · `QuantumLearning.ProcessReading.test`, `QuantumLearning.ProcessReading.slab`
- `PaperAuditProcessWeight.lean` · `QuantumLearning.ProcessReading.pair_sum`, `QuantumLearning.ProcessReading.slab_one`, `QuantumLearning.ProcessReading.homogeneous`
- `PaperAuditProcessSlack.lean` · `QuantumLearning.ProcessReading.slack_nonneg`
- `PaperAuditProcessPlace.lean` · `QuantumLearning.ProcessReading.place_pair`, `QuantumLearning.ProcessReading.place_score`, `QuantumLearning.ProcessReading.place_slack`, `QuantumLearning.ProcessReading.place_difference`
- `PaperAuditProcessCompletion.lean` · `QuantumLearning.ProcessReading.completion`
- `PaperAuditProcessBound.lean` · `QuantumLearning.ProcessReading.dual`, `QuantumLearning.ProcessReading.reference`
- `PaperAuditProcessCompact.lean` · `QuantumLearning.ProcessReading.compact_tests`
- `PaperAuditProcessOptimum.lean` · `QuantumLearning.ProcessReading.score_le`, `QuantumLearning.ProcessReading.guessing`, `QuantumLearning.ProcessReading.optimum`
- `PaperAuditProcessSheet.lean` · `QuantumLearning.ProcessReading.tilted_power`, `QuantumLearning.ProcessReading.weighted_copies`, `QuantumLearning.ProcessReading.expected_power`, `QuantumLearning.ProcessReading.split`
- `PaperAuditProcessMoment.lean` · `QuantumLearning.ProcessReading.tensor_bound`, `QuantumLearning.ProcessReading.score_weight`, `QuantumLearning.ProcessReading.moment`
- `PaperAuditProcessSeparate.lean` · `QuantumLearning.ProcessReading.pair_prod`, `QuantumLearning.ProcessReading.separate`, `QuantumLearning.ProcessReading.power_eq`
- `PaperAuditProcessPrior.lean` · `QuantumLearning.ProcessReading.ensemble`, `QuantumLearning.ProcessReading.iid`, `QuantumLearning.ProcessReading.input_law`
- `PaperAuditProcessQuota.lean` · `QuantumLearning.ProcessReading.quota_discount`, `QuantumLearning.ProcessReading.pass_le_one`, `QuantumLearning.ProcessReading.pass_zero_eq`, `QuantumLearning.ProcessReading.upper_quota`
- `PaperAuditMProcessPattern.lean` · `QuantumLearning.ProcessReading.copies_pattern`
- `PaperAuditMProcessLaw.lean` · `QuantumLearning.ProcessReading.copies_law`, `QuantumLearning.ProcessReading.copies_mass`, `QuantumLearning.ProcessReading.copies_cdf`, `QuantumLearning.ProcessReading.copies_ge_mass`
- `PaperAuditProcessAll.lean` · `QuantumLearning.ProcessReading.universal`, `QuantumLearning.ProcessReading.best`, `QuantumLearning.ProcessReading.all_quotas`
- `PaperAuditProcessExponent.lean` · `QuantumLearning.ProcessReading.exponents`
- `PaperAuditMQuotaTails.lean` · `QuantumLearning.PaperAudit.Quota.tailBase_mem`, `QuantumLearning.PaperAudit.Quota.upper_tail_le`, `QuantumLearning.PaperAudit.Quota.lower_tail_le`, `QuantumLearning.PaperAudit.Quota.upper_tail`, `QuantumLearning.PaperAudit.Quota.lower_tail`
- `PaperAuditProcessGap.lean` · `QuantumLearning.ProcessReading.score_nonneg`, `QuantumLearning.ProcessReading.above`, `QuantumLearning.ProcessReading.below`, `QuantumLearning.ProcessReading.amplify`

### D156 · Borrowing a call

**Lean** · Lines 2986–3003

I store the unknown list in a register inaccessible to the circuit. Each call addresses one device. The circuit can keep quantum memory and choose the next address from the record.

- `PaperAuditPooledState.lean` · `QuantumLearning.GateTetra.Pooled.gram_reduce`, `QuantumLearning.GateTetra.Pooled.rows_apply`, `QuantumLearning.GateTetra.Pooled.physical_call`
- `PaperAuditPooledInstrument.lean` · `QuantumLearning.GateTetra.Pooled.split_gram`, `QuantumLearning.GateTetra.Pooled.label_only`
- `PaperAuditPooledLaboratory.lean` · `QuantumLearning.GateTetra.Pooled.born`, `QuantumLearning.GateTetra.Pooled.recorded`
- `PaperAuditPooledRun.lean` · `QuantumLearning.GateTetra.Pooled.blank`, `QuantumLearning.GateTetra.Pooled.from_lab`, `QuantumLearning.GateTetra.Pooled.unrestricted`, `QuantumLearning.GateTetra.Pooled.accuracy`, `QuantumLearning.GateTetra.Pooled.finite_lab`
- `PaperAuditPooledNormalization.lean` · `QuantumLearning.GateTetra.Pooled.clean_diag`, `QuantumLearning.GateTetra.Pooled.Tree.mass`, `QuantumLearning.GateTetra.Pooled.probabilities`
- `PaperAuditPooledAddress.lean` · `QuantumLearning.GateTetra.Pooled.expand_pos`, `QuantumLearning.GateTetra.Pooled.expand_pull`, `QuantumLearning.GateTetra.Pooled.at_address`
- `PaperAuditPooledTable.lean` · `QuantumLearning.GateTetra.Pooled.ledger_psd`, `QuantumLearning.GateTetra.Pooled.tally_le`, `QuantumLearning.GateTetra.Pooled.rest_psd`, `QuantumLearning.GateTetra.Pooled.now`, `QuantumLearning.GateTetra.Pooled.later`
- `PaperAuditPooledMetric.lean` · `QuantumLearning.GateTetra.Pooled.charge_bounds`, `QuantumLearning.GateTetra.Pooled.next_charge`, `QuantumLearning.GateTetra.Pooled.final_charge`

### D157 · Two matrix inequalities

**Lean** · Lines 3005–3019

One matrix inequality bounds the score for guessing now. The other bounds the change in the score after a clean call.

- `PaperAuditPooledProjection.lean` · `QuantumLearning.GateTetra.Pooled.Projector.price_psd`, `QuantumLearning.GateTetra.Pooled.Projector.product`, `QuantumLearning.GateTetra.Pooled.sandwich`
- `PaperAuditPooledCompare.lean` · `QuantumLearning.GateTetra.Pooled.rank_bound`, `QuantumLearning.GateTetra.Pooled.compare`
- `PaperAuditPooledConstants.lean` · `QuantumLearning.GateTetra.Pooled.stage`, `QuantumLearning.GateTetra.Pooled.query_check`, `QuantumLearning.GateTetra.Pooled.read_check`, `QuantumLearning.GateTetra.Pooled.charge_check`
- `PaperAuditPooledRead.lean` · `QuantumLearning.GateTetra.Pooled.flat`, `QuantumLearning.GateTetra.Pooled.overlap_point`, `QuantumLearning.GateTetra.Pooled.read`, `QuantumLearning.GateTetra.Pooled.read_psd`, `QuantumLearning.GateTetra.Pooled.read_apply`
- `PaperAuditPooledControlled.lean` · `QuantumLearning.GateTetra.Pooled.propagate`, `QuantumLearning.GateTetra.Pooled.pull_entry`, `QuantumLearning.GateTetra.Pooled.isometry`
- `PaperAuditPooledCall.lean` · `QuantumLearning.GateTetra.Pooled.mean`, `QuantumLearning.GateTetra.Pooled.compression`, `QuantumLearning.GateTetra.Pooled.one_call`

### D158 · What if the call fails?

**Lean** · Lines 3021–3034

The upper bound allows disclosure of faults and the affected labels. The chance of at most 100 errors stays below 1/12,000 at two million calls and below 1/75 at 2,001,000 calls.

- `PaperAuditPooledFault.lean` · `QuantumLearning.GateTetra.Pooled.before`, `QuantumLearning.GateTetra.Pooled.after`, `QuantumLearning.GateTetra.Pooled.same_value`
- `PaperAuditPooledReduced.lean` · `QuantumLearning.GateTetra.Pooled.rp_order`, `QuantumLearning.GateTetra.Pooled.reduction`, `QuantumLearning.GateTetra.Pooled.pairing`, `QuantumLearning.GateTetra.Pooled.unchanged`
- `PaperAuditPooledPotential.lean` · `QuantumLearning.GateTetra.Pooled.good`, `QuantumLearning.GateTetra.Pooled.corrupted`, `QuantumLearning.GateTetra.Pooled.charge_mixture`, `QuantumLearning.GateTetra.Pooled.combined`
- `PaperAuditPooledScore.lean` · `QuantumLearning.GateTetra.Pooled.diagonal_entry`, `QuantumLearning.GateTetra.Pooled.paid`, `QuantumLearning.GateTetra.Pooled.terminal_bound`
- `PaperAuditPooledTree.lean` · `QuantumLearning.GateTetra.Pooled.average_sum`, `QuantumLearning.GateTetra.Pooled.average_mix`, `QuantumLearning.GateTetra.Pooled.bank_sum`, `QuantumLearning.GateTetra.Pooled.Tree.nonnegative`
- `PaperAuditPooledDepth.lean` · `QuantumLearning.GateTetra.Pooled.update`, `QuantumLearning.GateTetra.Pooled.Tree.pays`
- `PaperAuditPooledBudget.lean` · `QuantumLearning.GateTetra.Pooled.start_entry`, `QuantumLearning.GateTetra.Pooled.initial`, `QuantumLearning.GateTetra.Pooled.power`, `QuantumLearning.GateTetra.Pooled.pooled`
- `PaperAuditPooledExponential.lean` · `QuantumLearning.GateTetra.Pooled.scale`, `QuantumLearning.GateTetra.Pooled.headroom`, `QuantumLearning.GateTetra.Pooled.grouped`
- `PaperAuditPooledMillion.lean` · `QuantumLearning.GateTetra.Pooled.shared`, `QuantumLearning.GateTetra.Pooled.extra`, `QuantumLearning.GateTetra.Pooled.more`, `QuantumLearning.GateTetra.Pooled.million_devices`
- `PaperAuditPooledSeparation.lean` · `QuantumLearning.GateTetra.Pooled.million_shared`, `QuantumLearning.GateTetra.Pooled.limits`

### D159 · Which rotations should I try again?

**Lean** · Lines 3036–3067

Two calls give a guess or a request for a third call. The remaining state on a request lets me distinguish the four rotations perfectly when all three calls work. The circuit receives no fault flags.

- `RetryGeometry.lean` · `QuantumLearning.GateTetra.Retry.third_call`, `QuantumLearning.GateTetra.Retry.gram_post`, `QuantumLearning.GateTetra.Retry.gram_retained`
- `RetryWeights.lean` · `QuantumLearning.GateTetra.Retry.x_exact`, `QuantumLearning.GateTetra.Retry.y_bounds`, `QuantumLearning.GateTetra.Retry.rate_split`, `QuantumLearning.GateTetra.Retry.robust186`
- `RetryDecode.lean` · `QuantumLearning.GateTetra.Retry.decode_post`, `QuantumLearning.GateTetra.Retry.proj_star`, `QuantumLearning.GateTetra.Retry.proj_sq`
- `RetryInstrument.lean` · `QuantumLearning.GateTetra.Retry.complete`, `QuantumLearning.GateTetra.Retry.on_guess`, `QuantumLearning.GateTetra.Retry.on_again`, `QuantumLearning.GateTetra.Retry.on_rest`
- `RetryReadout.lean` · `QuantumLearning.GateTetra.Retry.readout_complete`, `QuantumLearning.GateTetra.Retry.retry_readout`, `QuantumLearning.GateTetra.Retry.first_law`, `QuantumLearning.GateTetra.Retry.third_law`, `QuantumLearning.GateTetra.Retry.retry_prob`, `QuantumLearning.GateTetra.Retry.error_prob`
- `RetryFaults.lean` · `QuantumLearning.GateTetra.Retry.clean_born`, `QuantumLearning.GateTetra.Retry.device_bounds`, `QuantumLearning.GateTetra.Retry.per_device`
- `RetryKets.lean` · `QuantumLearning.GateTetra.Retry.weight_inst`, `QuantumLearning.GateTetra.Retry.tick_valid`, `QuantumLearning.GateTetra.Retry.seed_pure`, `QuantumLearning.GateTetra.Retry.reset_valid`, `QuantumLearning.GateTetra.Retry.reset_acts`
- `RetryCircuit.lean` · `QuantumLearning.GateTetra.Retry.Circuit.fits_bind`, `QuantumLearning.GateTetra.Retry.Circuit.val_const`, `QuantumLearning.GateTetra.Retry.Circuit.val_bind`, `QuantumLearning.GateTetra.Retry.Circuit.val_mono`
- `RetryDamage.lean` · `QuantumLearning.GateTetra.Retry.Circuit.val_range`, `QuantumLearning.GateTetra.Retry.Circuit.damage`, `QuantumLearning.GateTetra.Retry.noise_price`
- `RetryTransfer.lean` · `QuantumLearning.GateTetra.Retry.transposed`, `QuantumLearning.GateTetra.Retry.stack_iso`, `QuantumLearning.GateTetra.Retry.take_valid`, `QuantumLearning.GateTetra.Retry.substituted`
- `RetryCompile.lean` · `QuantumLearning.GateTetra.Retry.compile`
- `RetryPrior.lean` · `QuantumLearning.GateTetra.Retry.implement`, `QuantumLearning.GateTetra.Retry.implement_above`, `QuantumLearning.GateTetra.Retry.implement_atLeast`
- `RetryOperators.lean` · `QuantumLearning.GateTetra.Retry.second_vector`, `QuantumLearning.GateTetra.Retry.third_vector`, `QuantumLearning.GateTetra.Retry.row_prob`, `QuantumLearning.GateTetra.Retry.end_complete`, `QuantumLearning.GateTetra.Retry.split_complete`
- `RetryProbe.lean` · `QuantumLearning.GateTetra.Retry.probe_budget`, `QuantumLearning.GateTetra.Retry.probe_fits`, `QuantumLearning.GateTetra.Retry.probe_zero`
- `RetryIdeal.lean` · `QuantumLearning.GateTetra.Retry.late_value`, `QuantumLearning.GateTetra.Retry.clean_miss`, `QuantumLearning.GateTetra.Retry.clean_retry`
- `RetryObserved.lean` · `QuantumLearning.GateTetra.Retry.bins_eval`, `QuantumLearning.GateTetra.Retry.trial_miss`, `QuantumLearning.GateTetra.Retry.trial_use`
- `RetrySingle.lean` · `QuantumLearning.GateTetra.Retry.single_error`, `QuantumLearning.GateTetra.Retry.single_retry`, `QuantumLearning.GateTetra.Retry.all_limit`, `QuantumLearning.GateTetra.Retry.cost242`, `QuantumLearning.GateTetra.Retry.cost186`
- `RetryChannel.lean` · `QuantumLearning.GateTetra.Retry.represents`, `QuantumLearning.GateTetra.Retry.kraus_sum`, `QuantumLearning.GateTetra.Retry.onFirst_valid`, `QuantumLearning.GateTetra.Retry.rate_noise`

### D160 · How far will the reserve go?

**Lean** · Lines 3069–3092

I bound the probability of too many errors and of too many requests separately. With 10,000 extra calls the circuit succeeds with probability above 99.998% on each fixed list of a million rotations.

- `RetryReserve.lean` · `QuantumLearning.GateTetra.Retry.robust242`, `QuantumLearning.GateTetra.Retry.half_percent`
- `RetryCount.lean` · `QuantumLearning.GateTetra.Retry.count_mono`, `QuantumLearning.GateTetra.Retry.success_unit`, `QuantumLearning.GateTetra.Retry.enforce`
- `RetryTails.lean` · `QuantumLearning.GateTetra.Retry.error_moment`, `QuantumLearning.GateTetra.Retry.retry_moment`, `QuantumLearning.GateTetra.Retry.two_tails`
- `RetryPowers.lean` · `QuantumLearning.GateTetra.Retry.error242`, `QuantumLearning.GateTetra.Retry.extra242`, `QuantumLearning.GateTetra.Retry.error186`, `QuantumLearning.GateTetra.Retry.extra186`, `QuantumLearning.GateTetra.Retry.two_numbers`
- `RetryMillion.lean` · `QuantumLearning.GateTetra.Retry.half_blocks`, `QuantumLearning.GateTetra.Retry.million_pass`, `QuantumLearning.GateTetra.Retry.reserve_cost`
- `RetryAsymptotic.lean` · `QuantumLearning.GateTetra.Retry.tail_scale`, `QuantumLearning.GateTetra.Retry.extra_cost`, `QuantumLearning.GateTetra.Retry.three_per_thousand`, `QuantumLearning.GateTetra.Retry.success_limit`
- `RetryList.lean` · `QuantumLearning.GateTetra.Retry.visit_fits`, `QuantumLearning.GateTetra.Retry.read_fits`, `QuantumLearning.GateTetra.Retry.add_error`, `QuantumLearning.GateTetra.Retry.final_errors`
- `RetryCredit.lean` · `QuantumLearning.GateTetra.Retry.credit_step`, `QuantumLearning.GateTetra.Retry.visit_credit`, `QuantumLearning.GateTetra.Retry.read_credit`
- `RetryOperational.lean` · `QuantumLearning.GateTetra.Retry.program_bound`, `QuantumLearning.GateTetra.Retry.million_program`, `QuantumLearning.GateTetra.Retry.every_length`, `QuantumLearning.GateTetra.Retry.risk_vanishes`, `QuantumLearning.GateTetra.Retry.pass_unit`
- `RetryComparison.lean` · `QuantumLearning.GateTetra.Retry.million_witness`, `QuantumLearning.GateTetra.Retry.million_comparison`, `QuantumLearning.GateTetra.Retry.general_comparison`, `QuantumLearning.GateTetra.Retry.limit_one`, `QuantumLearning.GateTetra.Retry.limit_zero`
- `RetryMatched.lean` · `QuantumLearning.GateTetra.Retry.tester_million`, `QuantumLearning.GateTetra.Retry.matched_million`, `QuantumLearning.GateTetra.Retry.matched_limits`

### D161 · The probability of passing the entire list

**Lean** · Lines 3094–3112

I take the supremum of the probability of at most 100 mistakes over sequential circuits at each budget. With independent uniform draws the optimum increases by a factor greater than 12,333 between 2,000,000 and 2,010,000 calls.

- `BudgetInterval.lean` · `QuantumLearning.GateTetra.Retry.pass_normalized`, `QuantumLearning.GateTetra.Retry.sequential_interval`
- `EventPass.lean` · `QuantumLearning.GateTetra.Retry.Tests.nonempty`, `QuantumLearning.GateTetra.Retry.Tests.range`, `QuantumLearning.GateTetra.Retry.Tests.le_best`, `QuantumLearning.GateTetra.Retry.Tests.best_le`, `QuantumLearning.GateTetra.Retry.Tests.monotone`, `QuantumLearning.GateTetra.Retry.Tests.unit`, `QuantumLearning.GateTetra.Retry.program_class_tests`, `QuantumLearning.GateTetra.Retry.pooled_tests`
- `EventMillion.lean` · `QuantumLearning.GateTetra.Retry.Tests.positive`, `QuantumLearning.GateTetra.Retry.Tests.low`, `QuantumLearning.GateTetra.Retry.Tests.middle`, `QuantumLearning.GateTetra.Retry.Tests.high`, `QuantumLearning.GateTetra.Retry.Tests.million`
- `EventCompare.lean` · `QuantumLearning.GateTetra.Retry.best_pass_comparison`, `QuantumLearning.GateTetra.Retry.flag_comparison`, `QuantumLearning.GateTetra.Retry.fixed_program_ratio`

### D162 · Which experiment can realize a given record?

**Guide** · Lines 3114–3114

Three calls, diagonal support and two coherent orders.

- `OrderComparison.lean` · `Phase.ThreeCalls.three_calls`
- `OrderAllThree.lean` · `Phase.ThreeCalls.full_three_calls`

### D163 · A reduction that preserves every probability

**Lean** · Lines 3116–3139

Compression to the channel support and independent phase cancellation on each subset.

- `OrderSupportMap.lean` · `Phase.ThreeCalls.cut_law`, `Phase.ThreeCalls.compressed_three`
- `OrderNormalize.lean` · `Phase.ThreeCalls.cancel`
- `OrderMasks.lean` · `Phase.ThreeCalls.mask000`, `Phase.ThreeCalls.mask001`, `Phase.ThreeCalls.mask002`, `Phase.ThreeCalls.mask010`, `Phase.ThreeCalls.mask011`, `Phase.ThreeCalls.mask012`, `Phase.ThreeCalls.mask020`, `Phase.ThreeCalls.mask021`, `Phase.ThreeCalls.mask022`, `Phase.ThreeCalls.mask100`, `Phase.ThreeCalls.mask101`, `Phase.ThreeCalls.mask102`, `Phase.ThreeCalls.mask110`, `Phase.ThreeCalls.mask111`, `Phase.ThreeCalls.mask112`, `Phase.ThreeCalls.mask120`, `Phase.ThreeCalls.mask121`, `Phase.ThreeCalls.mask122`, `Phase.ThreeCalls.mask200`, `Phase.ThreeCalls.mask201`, `Phase.ThreeCalls.mask202`, `Phase.ThreeCalls.mask210`, `Phase.ThreeCalls.mask211`, `Phase.ThreeCalls.mask212`, `Phase.ThreeCalls.mask220`, `Phase.ThreeCalls.mask221`, `Phase.ThreeCalls.mask222`
- `OrderPlate.lean` · `Phase.ThreeCalls.plate_full`, `Phase.ThreeCalls.plate_last`
- `OrderShortFull.lean` · `Phase.ThreeCalls.pair_full`
- `OrderUniversal.lean` · `Phase.ThreeCalls.universal_two`

### D164 · How to divide the diagonal

**Lean** · Lines 3141–3158

A nonnegative scaling and the edge costs allocate the entire diagonal between the two choices of last call.

- `OrderCompare.lean` · `Phase.ThreeCalls.comparison_psd`
- `OrderScale.lean` · `Phase.ThreeCalls.positive_scale`
- `OrderDominance.lean` · `Phase.ThreeCalls.dominates_psd`
- `OrderGauge.lean` · `Phase.ThreeCalls.budget_plate`
- `OrderAllocate.lean` · `Phase.ThreeCalls.allocate`
- `OrderTwoParts.lean` · `Phase.ThreeCalls.two_parts`

### D165 · Building the circuit

**Lean** · Lines 3160–3173

The branches, interference terms, common Gram matrix and final measurement recover the full record for all phase assignments.

- `OrderControlled.lean` · `Phase.ThreeCalls.make_two`
- `OrderInterference.lean` · `Phase.ThreeCalls.interference`
- `OrderRecord.lean` · `Phase.ThreeCalls.apparatus`
- `OrderReadout.lean` · `Phase.ThreeCalls.list_gram`
- `OrderPOVM.lean` · `Phase.ThreeCalls.realizes_all`
- `OrderHeterogeneous.lean` · `Phase.ThreeCalls.heterogeneous`
- `PaperAuditMOrders.lean` · `QuantumLearning.PaperAudit.Middle.Orders.prescribed_first`

### D166 · Identical settings and the exact comparison

**Lean** · Lines 3175–3187

Covariant averaging preserves the derivative and measurement objective. The three reduced matrix classes give the same experiments on the specified family.

- `OrderHarmonic.lean` · `Phase.ThreeCalls.product_phase`
- `OrderDerivative.lean` · `Phase.ThreeCalls.simulation_fisher`
- `OrderOrbit.lean` · `Phase.ThreeCalls.average_last`
- `OrderReduced.lean` · `Phase.ThreeCalls.reduces_joint`, `Phase.ThreeCalls.reduces_fixed`, `Phase.ThreeCalls.reduces_parallel`
- `OrderComparison.lean` · `Phase.ThreeCalls.three_calls`

### D167 · Which values of the common coefficient are possible?

**Lean** · Lines 3189–3208

The coefficient bounds include vanishing diagonal entries and the positive semidefinite boundary.

- `OrderNecessary.lean` · `Phase.ThreeCalls.cube_necessary`, `Phase.ThreeCalls.slice_necessary`
- `OrderQuadratic.lean` · `Phase.ThreeCalls.cube_quad`, `Phase.ThreeCalls.slice_quad`
- `OrderSuffices.lean` · `Phase.ThreeCalls.slice_complex`
- `OrderDomain.lean` · `Phase.ThreeCalls.edge_cap`, `Phase.ThreeCalls.recover_slices`
- `OrderCube.lean` · `Phase.ThreeCalls.cube_bound`

### D168 · Rational bounds without a numerical optimizer

**Lean** · Lines 3210–3266

The exact witnesses, positive pivots, upper support inequalities and all six endpoints are checked. The computation supplies the witness entries.

- `OrderStateLDL.lean` · `Phase.ThreeCalls.state_pd`
- `OrderParallelLDL.lean` · `Phase.ThreeCalls.parallel_pd`
- `OrderFixedLDL.lean` · `Phase.ThreeCalls.fixed_pd`
- `OrderJointLDL.lean` · `Phase.ThreeCalls.joint_pd`
- `OrderAchieved.lean` · `Phase.ThreeCalls.parallel_lower`, `Phase.ThreeCalls.fixed_lower`, `Phase.ThreeCalls.joint_lower`
- `OrderUpper.lean` · `Phase.ThreeCalls.strict_upper`
- `OrderSix.lean` · `Phase.ThreeCalls.six`, `Phase.ThreeCalls.separated`
- `OrderAllThree.lean` · `Phase.ThreeCalls.full_three_calls`

### D169 · Optimal measurements with compulsory resets

**Guide** · Lines 3268–3268

Comparison of experiments with an external archive across compulsory resets.

- `ResetBridgeSandwich.lean` · `QuantumLearning.Reset.schedule_sandwich`

### D170 · Combining weak binary records

**Lean** · Lines 3270–3287

Independent sign records and their finite-contrast lower bound.

- `ResetBridgeSigns.lean` · `QuantumLearning.Reset.Records.product_radius`, `QuantumLearning.Reset.Records.polar_separation`
- `ResetBridgeAngles.lean` · `QuantumLearning.Reset.Records.product_separation`
- `ResetBridgeWeak.lean` · `QuantumLearning.Reset.Records.weak_signs`

### D171 · Attaining the two terms in the contrast

**Lean** · Lines 3289–3319

One decision reads bounded reports. The other combines phase signs from separate blocks.

- `ResetBridgeFault.lean` · `QuantumLearning.Reset.Records.fault_decision`
- `ResetBridgeFresh.lean` · `QuantumLearning.Reset.Records.report_decision`
- `ResetBridgeGrid.lean` · `QuantumLearning.Reset.onGrid.diluted`
- `ResetBridgeReadout.lean` · `QuantumLearning.Reset.phase_decision`
- `ResetBridgeComparison.lean` · `QuantumLearning.Reset.reset_decision`

### D172 · Splitting a finite difference

**Lean** · Lines 3321–3346

Intersection of the moment and amplitude tests permits different normalizing testers before the dual split.

- `ResetBridgeReports.lean` · `QuantumLearning.Reset.cap_program`
- `ResetBridgeExtension.lean` · `QuantumLearning.Reset.support_split`
- `ResetBridgeBalls.lean` · `QuantumLearning.Reset.residual_absorbs`
- `ResetBridgeBudget.lean` · `QuantumLearning.Reset.intersection_program`, `QuantumLearning.Reset.polar_decomposition`
- `ResetBridgeSplit.lean` · `QuantumLearning.Reset.finite_split`

### D173 · Moving from the midpoint to the endpoints

**Lean** · Lines 3348–3371

The midpoint derivative, shifted process and normalization correction on an individual block.

- `ResetBridgeFisher.lean` · `QuantumLearning.Reset.recover_block`
- `ResetBridgeMove.lean` · `QuantumLearning.Reset.info_move`, `QuantumLearning.Reset.compensated_phase`
- `ResetBridgeBlock.lean` · `QuantumLearning.Reset.block_bound`
- `ResetBridgeKernel.lean` · `QuantumLearning.Reset.respects.move`
- `ResetBridgeSegment.lean` · `QuantumLearning.Reset.segment_block`

### D174 · The stored quantum outputs

**Lean** · Lines 3373–3378

Preserved quantum outputs and terminal readout are included in the sum of the charges along histories.

- `ResetBridgeArchive.lean` · `QuantumLearning.Reset.Archive.Plan.readout`
- `ResetBridgeMass.lean` · `QuantumLearning.Reset.Archive.instrument_mass`
- `ResetBridgeDerivative.lean` · `QuantumLearning.Reset.Archive.product_derivative`
- `ResetBridgeAccount.lean` · `QuantumLearning.Reset.Archive.sum_bill`
- `ResetBridgeSensitive.lean` · `QuantumLearning.Reset.Archive.Plan.sensitive`
- `ResetBridgeSchedules.lean` · `QuantumLearning.Reset.path_triangle`
- `PaperAuditMArchiveFactor.lean` · `QuantumLearning.PaperAudit.Middle.ArchiveFactor.decoder`, `QuantumLearning.PaperAudit.Middle.ArchiveFactor.block`
- `ResetBridgeResidual.lean` · `QuantumLearning.Reset.Archive.residual_bound`, `QuantumLearning.Reset.Archive.centered_residual`

### D175 · The integral

**Lean** · Lines 3380–3394

The full interval estimate, including the zero case and the numerical constants, yields the binary factor 32.

- `ResetBridgeIntegral.lean` · `QuantumLearning.Reset.full_segment`
- `ResetBridgeLine.lean` · `QuantumLearning.Reset.Archive.Plan.along`
- `ResetBridgeUpper.lean` · `QuantumLearning.Reset.archive_upper`
- `ResetBridgePhysical.lean` · `QuantumLearning.Reset.physical_reset`
- `ResetBridgeSandwich.lean` · `QuantumLearning.Reset.schedule_sandwich`
- `PaperAuditMMixing.lean` · `QuantumLearning.PaperAudit.Middle.Mixing.report_mixture`, `QuantumLearning.PaperAudit.Middle.Mixing.report_limit`, `QuantumLearning.PaperAudit.Middle.Mixing.block_limit`, `QuantumLearning.PaperAudit.Middle.Mixing.family_limit`
- `ResetBridgePhase.lean` · `QuantumLearning.Reset.phase_mixture`

### D176 · Directions, estimates and lifetime

**Lean** · Lines 3396–3413

Scalar information through resets, convex mixtures for prescribed derivatives and the rank-dependent covariance comparison.

- `ResetBridgeLocalArchive.lean` · `QuantumLearning.Reset.Precision.upper`
- `ResetBridgeLocalList.lean` · `QuantumLearning.Reset.Precision.Surface.reset_ten`
- `ResetBridgeNuisance.lean` · `QuantumLearning.Reset.Precision.prescribed_scalar`
- `ResetBridgeDirections.lean` · `QuantumLearning.Reset.Precision.prescribed_vector`
- `ResetBridgeOptimalInfo.lean` · `QuantumLearning.Reset.Precision.Surface.info_eq`, `QuantumLearning.Reset.Precision.Surface.optimal_bound`

### D177 · Comparison with a laboratory that never resets

**Lean** · Lines 3415–3424

The lifetime factors compare with one uninterrupted laboratory, including the clock obstruction for each factor.

- `ResetBridgeInformationPrice.lean` · `QuantumLearning.Reset.Precision.Surface.information_price`
- `ResetBridgeGridRate.lean` · `QuantumLearning.Reset.Precision.rate_bounds`
- `ResetBridgeContrastPrice.lean` · `QuantumLearning.Reset.Precision.hardware_binary`
- `ResetBridgeClockReadout.lean` · `QuantumLearning.Reset.Precision.Clock.schedule_exact`
- `ResetBridgeClockObstruction.lean` · `QuantumLearning.Reset.Precision.Clock.contrast_obstruction`

### D178 · Proofs for certification

**Guide** · Lines 3426–3426

Appendix heading.

### D179 · A two-dimensional endpoint

**Lean** · Lines 3428–3451

The noisy two-dimensional alternative, coefficient bound, arc interpolation and the exact entangled-probe identity for unitary alternatives.

- `CertFiniteNoise.lean` · `Phase.Certification.Finite.qubit_noise`
- `StopBridgeNoiseRows.lean` · `Phase.Certification.Integrated.Noise.leading_norm`, `Phase.Certification.Integrated.Noise.vector_bound`
- `StopBridgeNoiseJoint.lean` · `Phase.Certification.Integrated.Noise.ChannelConfidence.log_price`
- `StopBridgeArcSites.lean` · `Phase.Certification.Integrated.Arc.spacing`
- `StopBridgeArcInterpolate.lean` · `Phase.Certification.Integrated.Arc.interpolate_one`
- `StopBridgeArcSpecial.lean` · `Phase.Certification.Integrated.Arc.special`
- `CertFiniteQubit.lean` · `Phase.Certification.Finite.anticommutator`
- `CertFiniteCentered.lean` · `Phase.Certification.Finite.center_radius`
- `CertFiniteExact.lean` · `Phase.Certification.Finite.qubit_exact`
- `CertFiniteImprovement.lean` · `Phase.Certification.Finite.exact_promise`

### D180 · Implementation and uniform compression estimates

**Guide** · Lines 3453–3453

Appendix heading.

### D181 · The decoder

**Lean** · Lines 3455–3464

The two branches, completion on the discarded subspace and the action of the resulting channel on the off-diagonal column.

- `CertFiniteDecoder.lean` · `Phase.Certification.Finite.decode_complete`, `Phase.Certification.Finite.decoder_off`
- `CertFiniteCoherence.lean` · `Phase.Certification.Finite.block_column`, `Phase.Certification.Finite.column_law`
- `CertFiniteDiscard.lean` · `Phase.Certification.Finite.complement_encode`
- `CertFiniteIterate.lean` · `Phase.Certification.Finite.output_column`

### D182 · Averaging powers

**Lean** · Lines 3466–3473

Telescoping a contraction, averaging and conversion of a squared distance to the rejection probability.

- `CertPower.lean` · `Phase.Certification.power_sum_distance`, `Phase.Certification.power_average`
- `CertTrace.lean` · `Phase.Certification.operator_sq_trace`, `Phase.Certification.contraction_loss`
- `CertFiniteLottery.lean` · `Phase.Certification.Finite.uniformity`

### D183 · Finding a large compression

**Lean** · Lines 3475–3504

Random phases, two independent frames, the polarization identity with a single retained direction and the probability bound.

- `CertFiniteMoments.lean` · `Phase.Certification.Finite.pair_moment`, `Phase.Certification.Finite.four_moment`
- `CertFiniteEnergy.lean` · `Phase.Certification.Finite.row_average`
- `CertFiniteProjection.lean` · `Phase.Certification.Finite.flat_mean`, `Phase.Certification.Finite.flat_second`
- `CertFinitePolar.lean` · `Phase.Certification.Finite.polar`
- `CertFinitePolarize.lean` · `Phase.Certification.Finite.normalize_eval`
- `CertFiniteCompression.lean` · `Phase.Certification.Finite.compression`

### D184 · A bound for each path of the controller

**Lean** · Lines 3506–3530

Random hidden line, second moment and the restriction imposed by the retained register.

- `StopBridgeCutsSecond.lean` · `Phase.Certification.Integrated.Cuts.compression_second`
- `StopBridgeCutsYoung.lean` · `Phase.Certification.Integrated.Cuts.tree`
- `StopBridgeTreeWords.lean` · `Phase.Certification.Integrated.Cuts.Tree.words`

### D185 · Propagation on the tree

**Lean** · Lines 3532–3552

Energy recurrence, observation and loss bound for one physical block.

- `StopBridgeTreeEnergy.lean` · `Phase.Certification.Integrated.Cuts.Tree.propagate`, `Phase.Certification.Integrated.Cuts.Tree.energy`, `Phase.Certification.Integrated.Cuts.Tree.amplitude`
- `StopBridgeTreeHellinger.lean` · `Phase.Certification.Integrated.Cuts.Tree.hell_record`
- `StopBridgeTreeLoss.lean` · `Phase.Certification.Integrated.Cuts.Tree.finite_block`

### D186 · Joining the blocks

**Lean** · Lines 3554–3567

Composing conditional bounds at histories and passing to a fixed-error lower bound.

- `StopBridgeTreeRelative.lean` · `Phase.Certification.Integrated.Cuts.Tree.averaged_loss`
- `StopBridgeCutsHellinger.lean` · `Phase.Certification.Integrated.Cuts.join`, `Phase.Certification.Integrated.Cuts.advantage`
- `StopBridgeCutsAverage.lean` · `Phase.Certification.Integrated.Cuts.averaged.rate_sum`
- `StopBridgeAdaptiveDefect.lean` · `Phase.Certification.Integrated.Cuts.Adaptive.fixed_price`

### D187 · A local entropy inequality for forward experiments

**Lean** · Lines 3569–3585 · S45

Poisson majorization after division by the vanishing factor, averaging over the arc and the degree-independent constant.

- `StopBridgeLocalEstimate.lean` · `Phase.Certification.Integrated.Local.local_estimate`, `Phase.Certification.Integrated.Local.penalty_bound`
- `StopBridgePoissonQuotient.lean` · `Phase.Certification.Integrated.Average.circle_majorant`, `Phase.Certification.Integrated.Average.slope_mean`
- `StopBridgeExponentialDisk.lean` · `Phase.Certification.Integrated.Average.phase_distance`
- `StopBridgeIntervalAverage.lean` · `Phase.Certification.Integrated.Average.numeric`, `Phase.Certification.Integrated.Average.combine`
- `StopBridgeLocalVector.lean` · `Phase.Certification.Integrated.Average.Assumptions.lifted_local`
- `StopBridgePhaseAverage.lean` · `Phase.Certification.Integrated.Average.Assumptions.phase_average`
- `PaperWitnessAveraging.lean` · `QuantumLearning.PaperWitness.Averaging.anchor`, `QuantumLearning.PaperWitness.Averaging.sphere`, `QuantumLearning.PaperWitness.Averaging.changed`, `QuantumLearning.PaperWitness.Averaging.distance_exact`, `QuantumLearning.PaperWitness.Averaging.admissible`, `QuantumLearning.PaperWitness.Averaging.average`

### D188 · Proof following A local entropy inequality for forward experiments

**Lean** · Lines 3587–3617

Poisson majorization after division by the vanishing factor, averaging over the arc and the degree-independent constant.

- `StopBridgeLocalEstimate.lean` · `Phase.Certification.Integrated.Local.local_estimate`, `Phase.Certification.Integrated.Local.penalty_bound`
- `StopBridgePoissonQuotient.lean` · `Phase.Certification.Integrated.Average.circle_majorant`, `Phase.Certification.Integrated.Average.slope_mean`
- `StopBridgeExponentialDisk.lean` · `Phase.Certification.Integrated.Average.phase_distance`
- `StopBridgeIntervalAverage.lean` · `Phase.Certification.Integrated.Average.numeric`, `Phase.Certification.Integrated.Average.combine`
- `StopBridgeLocalVector.lean` · `Phase.Certification.Integrated.Average.Assumptions.lifted_local`
- `StopBridgePhaseAverage.lean` · `Phase.Certification.Integrated.Average.Assumptions.phase_average`

### D189 · Application to a controller

**Lean** · Lines 3619–3633

Average the chain rule after fixing the alternative throughout a path. Isolated zeros are treated in extended entropy.

- `StopBridgeTreeEnergy.lean` · `Phase.Certification.Integrated.Cuts.Tree.amplitude`
- `StopBridgeAdaptiveEntropy.lean` · `Phase.Certification.Integrated.Cuts.Adaptive.fullKL`, `Phase.Certification.Integrated.Cuts.Adaptive.decision`
- `StopBridgeAdaptiveBudget.lean` · `Phase.Certification.Integrated.Cuts.Adaptive.budget`
- `StopBridgeAdaptiveLimit.lean` · `Phase.Certification.Integrated.Cuts.AtHorizon.confidence`

### D190 · A confidence bound charged to actual calls

**Lean** · Lines 3635–3651

Cost by actual calls, leading coefficients on paths and the logarithmic penalty on the two-dimensional arc.

- `StopBridgeExpectedPrice.lean` · `Phase.Certification.Integrated.pathModel.record`, `Phase.Certification.Integrated.pathModel.budget`, `Phase.Certification.Integrated.pathModel.arc`, `Phase.Certification.Integrated.pathModel.cyclic`
- `StopBridgeEntropyProcess.lean` · `Phase.Certification.Integrated.Transcript.process`
- `StopBridgeNoisePaths.lean` · `Phase.Certification.Integrated.Noise.Process.charged`
- `StopBridgeNoiseLimit.lean` · `Phase.Certification.Integrated.Noise.Limit.entropy`
- `StopBridgeArcNearest.lean` · `Phase.Certification.Integrated.Arc.root_log`
- `StopBridgeArcPenalty.lean` · `Phase.Certification.Integrated.Arc.root`
- `StopBridgeArcExpected.lean` · `Phase.Certification.Integrated.Arc.expected`
- `StopBridgePathGap.lean` · `Phase.Certification.Integrated.PathTest.endpoint`

### D191 · The first few calls with unrestricted memory

**Lean** · Lines 3653–3663

Coefficient bound on the first few calls, perfect-completeness restriction, crossover and matching protocol.

- `StopBridgeGeometric.lean` · `Phase.Certification.Integrated.Short.geo_parseval`, `Phase.Certification.Integrated.Short.sum_length`
- `StopBridgeShortJoint.lean` · `Phase.Certification.Integrated.Short.joint_mean`, `Phase.Certification.Integrated.Short.reject`
- `StopBridgeShortFault.lean` · `Phase.Certification.Integrated.Short.short_fault`, `Phase.Certification.Integrated.Short.log_miss`
- `StopBridgeShortPrice.lean` · `Phase.Certification.Integrated.Short.joint_exponent`
- `StopBridgeShortRisk.lean` · `Phase.Certification.Integrated.Short.each_budget`

### D192 · Classical records and an unbounded number of calls

**Lean** · Lines 3665–3673

Trace densities, finite preservation of selected expectations and truncation with target cost. A hard cap and an expected cost give distinct guarantees.

- `StopBridgeSectorDensity.lean` · `Phase.Certification.Integrated.Cuts.Sector.effect_event`, `Phase.Certification.Integrated.Cuts.Sector.output_event`
- `StopBridgeCubature.lean` · `Phase.Certification.Integrated.Sampling.cubature`
- `StopBridgeReduced.lean` · `Phase.Certification.Integrated.Cuts.Reduced.realized`
- `StopBridgeController.lean` · `Phase.Certification.Integrated.Cuts.Controller.realized`, `Phase.Certification.Integrated.Cuts.Controller.bounded`
- `StopBridgeControllerPrice.lean` · `Phase.Certification.Integrated.Cuts.Stops.Sequential.truncates`
- `StopBridgeExpectedLimit.lean` · `Phase.Certification.Integrated.Transcript.Horizon.entropy_limit`
- `StopBridgeKnownExpected.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.Pair.expected`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Known.Pair.entropy`
- `StopBridgeCoinPhysical.lean` · `Phase.Certification.Integrated.Cuts.Build.Coin.no_mean_substitution`
- `StopBridgeRouteExperiment.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Loop.Experiment.Capped.sequential`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Experiment.Capped.truncates`
- `StopBridgeRouteHard.lean` · `Phase.Certification.Integrated.Cuts.Sequential.Loop.Experiment.Capped.correct`, `Phase.Certification.Integrated.Cuts.Sequential.Loop.Experiment.Capped.cost_limit`

### D193 · Local precision with finite registers

**Guide** · Lines 3675–3675

Appendix heading.

### D194 · A simultaneous readout for complex directions

**Lean** · Lines 3677–3692

Individual and joint quadrature variances, imaginary parts, the attaining readout and the limiting ratio.

- `StopBridgeQuadratures.lean` · `Phase.UnitaryMemory.Quadratures.sensor`
- `StopBridgeQuadratureBasis.lean` · `Phase.UnitaryMemory.Quadratures.mode_gram`
- `StopBridgeQuadratureInput.lean` · `Phase.UnitaryMemory.Quadratures.overlap`
- `StopBridgeAxesLower.lean` · `Phase.UnitaryMemory.Quadratures.lower_joint`
- `StopBridgeAxesUpper.lean` · `Phase.UnitaryMemory.Quadratures.joint_optimum`
- `StopBridgeImaginary.lean` · `Phase.UnitaryMemory.Quadratures.discarded_imaginary`
- `StopBridgeAxisVariance.lean` · `Phase.UnitaryMemory.Quadratures.individual_minimum`
- `StopBridgeAxisGap.lean` · `Phase.UnitaryMemory.Quadratures.penalty_limit`

### D195 · The spectrum that can survive a cut

**Lean** · Lines 3694–3720

Projection characterization, square-root comparison and the pooling rule after a rank limit.

- `StopBridgeTailMinimum.lean` · `Phase.MemorySchedule.frame_tail`, `Phase.MemorySchedule.spectral_tail`
- `StopBridgeTailRoot.lean` · `Phase.MemorySchedule.TailLE.roots`, `Phase.MemorySchedule.TailLE.increases`
- `StopBridgePooling.lean` · `Phase.MemorySchedule.Cutoff.dominates`
- `StopBridgeMeanFormula.lean` · `Phase.MemorySchedule.Cutoff.minimum`

### D196 · An upper bound for orthogonal transitions

**Lean** · Lines 3722–3745

Rank and signal contraction at a cut, growth during a call and induction over a schedule.

- `StopBridgeOrthogonal.lean` · `Phase.MemorySchedule.clean_perp`, `Phase.MemorySchedule.retained_rank`
- `StopBridgeSignalGrowth.lean` · `Phase.MemorySchedule.before_instrument`
- `StopBridgeTailProcess.lean` · `Phase.MemorySchedule.processed_tail`, `Phase.MemorySchedule.query_tail`
- `StopBridgeAggregate.lean` · `Phase.MemorySchedule.proposals_tail`, `Phase.MemorySchedule.calls_gain`
- `StopBridgeTrack.lean` · `Phase.MemorySchedule.Track.call`
- `StopBridgeScheduledBound.lean` · `Phase.MemorySchedule.Observed.bound`
- `StopBridgeCapacityBound.lean` · `Phase.MemorySchedule.Capacity.Physical.bound`

### D197 · Attaining the bound and recovering the original outputs

**Lean** · Lines 3747–3773

Reduction to report directions, random assignment of derivative scales, recovery of coordinates and sharpness for the star sensor.

- `StopBridgeProjection.lean` · `Phase.MemorySchedule.Star.projection`, `Phase.MemorySchedule.Star.isotropic_lower`
- `StopBridgeShuffle.lean` · `Phase.MemorySchedule.Cutoff.subsets`
- `StopBridgeFilterBank.lean` · `Phase.MemorySchedule.Lottery.complete`, `Phase.MemorySchedule.Lottery.active`
- `StopBridgeLedgerUpdate.lean` · `Phase.MemorySchedule.Ledger.conditional`, `Phase.MemorySchedule.Ledger.amp_second`
- `StopBridgeArrangement.lean` · `Phase.MemorySchedule.arrangement`
- `StopBridgeSurvive.lean` · `Phase.MemorySchedule.restore`
- `StopBridgeStarMaximum.lean` · `Phase.MemorySchedule.Script.isotropic`, `Phase.MemorySchedule.star_maximum`
- `StopBridgeSharp.lean` · `Phase.MemorySchedule.Star.sharp`
- `StopBridgeCapacityEmulator.lean` · `Phase.MemorySchedule.Capacity.emulate`
- `StopBridgeCapacityMaximum.lean` · `Phase.MemorySchedule.Capacity.star_maximum`
- `StopBridgeCapacitySharp.lean` · `Phase.MemorySchedule.Capacity.least`, `Phase.MemorySchedule.Capacity.sharp`, `Phase.MemorySchedule.Capacity.necessary_cut`
- `StopBridgeCapacityUniversal.lean` · `Phase.MemorySchedule.Capacity.schedule`, `Phase.MemorySchedule.Capacity.no_loss`

### D198 · Preserving a record without classical memory

**Lean** · Lines 3775–3778

Flag erasure, indicators and the necessary memory on each cut.

- `StopBridgeCoherent.lean` · `Phase.UnitaryMemory.Senses.kept`, `Phase.UnitaryMemory.Senses.step`
- `StopBridgeLabelLaw.lean` · `Phase.UnitaryMemory.label_response`
- `StopBridgeCovariance.lean` · `Phase.UnitaryMemory.Feasible.register`
- `StopBridgeFisher.lean` · `Phase.UnitaryMemory.reproduce_fisher`
- `StopBridgeThreshold.lean` · `Phase.MemorySchedule.lossless_iff`
- `StopBridgeSharp.lean` · `Phase.MemorySchedule.Star.necessary_cut`
- `StopBridgeCapacityRecord.lean` · `Phase.MemorySchedule.Capacity.reproduce_physical`
- `StopBridgeCapacityNoLabels.lean` · `Phase.MemorySchedule.Capacity.LocalRecord.information`, `Phase.MemorySchedule.Capacity.record`
- `StopBridgeCapacityThreshold.lean` · `Phase.MemorySchedule.Capacity.threshold`, `Phase.MemorySchedule.Capacity.covariance_threshold`
- `StopBridgeCapacityEstimates.lean` · `Phase.MemorySchedule.Capacity.estimate_iff`, `Phase.MemorySchedule.Capacity.covariance`

### D199 · Memory and approximation for quantum outputs

**Guide** · Lines 3780–3780

Appendix heading.

### D200 · A witness for every input and sensor dimension

**Lean** · Lines 3782–3794

A weighted Hermitian frame, including traceless diagonal and off-diagonal directions.

- `StopBridgeSimplex.lean` · `Phase.EchoMemory.Probes.simplex_exists`
- `StopBridgeDiagonal.lean` · `Phase.EchoMemory.Probes.diag_gram`
- `StopBridgeWeighted.lean` · `Phase.EchoMemory.Probes.OffDiagonal.window`
- `StopBridgeOrbit.lean` · `Phase.EchoMemory.Probes.Orbit.mutual`
- `StopBridgeOrbitCount.lean` · `Phase.EchoMemory.Probes.Orbit.collect`
- `StopBridgeUniversalFrame.lean` · `Phase.EchoMemory.Probes.universal`

### D201 · The required output

**Lean** · Lines 3796–3817

Rank of the nominal component and the tangent images before each call.

- `StopBridgeWitness.lean` · `Phase.EchoMemory.Probes.desired_partial`, `Phase.EchoMemory.Probes.measured_partial`, `Phase.EchoMemory.Probes.Suitable.each_cut`
- `StopBridgeEachCut.lean` · `Phase.EchoMemory.Probes.witness`
- `ResetBridgeOutputThreshold.lean` · `QuantumLearning.Reset.Output.each_level`
- `ResetBridgeOutputPhysical.lean` · `QuantumLearning.Reset.Output.each_cut`

### D202 · A quantitative test for approximate outputs

**Lean** · Lines 3819–3830

Singular-value tail, accumulated defect and stability under errors in both the channel and the response.

- `StopBridgeBestRank.lean` · `Phase.EchoMemory.Probes.best_rank`
- `StopBridgeDeficit.lean` · `Phase.EchoMemory.Probes.pack_deficit`
- `StopBridgeScoreBound.lean` · `Phase.EchoMemory.Probes.Score.strict_margin`
- `StopBridgeRobust.lean` · `Phase.EchoMemory.Probes.Suitable.robust`
- `StopBridgeNominalMargin.lean` · `Phase.EchoMemory.Probes.nominal_threshold`
- `StopBridgeStable.lean` · `Phase.EchoMemory.Probes.Suitable.stability`, `Phase.EchoMemory.Probes.stable_witness`
- `ResetBridgeOutputRobust.lean` · `QuantumLearning.Reset.Output.robust`, `QuantumLearning.Reset.Output.stable`
- `ResetBridgeOutputStableLevels.lean` · `QuantumLearning.Reset.Output.stable_levels`

### D203 · Three unitary transformations near the identity

**Lean** · Lines 3832–3846

Three unital-map calculations and attaining designs for the unrestricted traceless tangent space.

- `StopBridgeSymmetricTest.lean` · `Phase.Operations.Queries.test_positive`
- `StopBridgeCountLower.lean` · `Phase.Operations.Queries.Full.inverse_lower`, `Phase.Operations.Queries.Full.transpose_lower`, `Phase.Operations.Queries.Full.conjugate_lower`
- `StopBridgeCountUpper.lean` · `Phase.Operations.Queries.inverse_design`, `Phase.Operations.Queries.transpose_design`, `Phase.Operations.Queries.conjugate_design`
- `StopBridgeTransformGates.lean` · `Phase.Operations.Queries.Full.adjoint_count`, `Phase.Operations.Queries.Full.transpose_count`, `Phase.Operations.Queries.Full.conjugate_count`
- `ResetBridgeOutputGatePhysical.lean` · `QuantumLearning.Reset.Output.gate_physical`
- `ResetBridgeOutputGateTest.lean` · `QuantumLearning.Reset.Output.gate_test`, `QuantumLearning.Reset.Output.gate_feedback`, `QuantumLearning.Reset.Output.gate_joint`, `QuantumLearning.Reset.Output.gate_least`
- `ResetBridgeOutputTransformations.lean` · `QuantumLearning.Reset.Output.transformations`

### D204 · A single replacement on an entire neighborhood

**Lean** · Lines 3848–3892

A direct dilation at the nominal channel, one sequential replacement and its error under repeated state and channel use. The two rates hold for physical circuits with feedback.

- `StopBridgeSmooth.lean` · `Phase.Radius.Approximates.matches`
- `StopBridgeParallel.lean` · `Phase.Radius.Uniform.parallel_bound`
- `StopBridgeReusable.lean` · `Phase.Radius.Approximates.adaptive`, `Phase.Radius.channel_upper`
- `StopBridgeRecover.lean` · `Phase.Radius.restored_pure`
- `StopBridgeCopies.lean` · `Phase.Radius.Density.bound`
- `StopBridgeStateUpper.lean` · `Phase.Radius.state_upper`
- `ResetBridgeOutputReferences.lean` · `QuantumLearning.Reset.Output.distance_pure`, `QuantumLearning.Reset.Output.distance_refs`
- `ResetBridgeOutputAdaptiveDiamond.lean` · `QuantumLearning.Reset.Output.Adaptive.diamond`
- `ResetBridgeOutputAdaptiveRadius.lean` · `QuantumLearning.Reset.Output.adaptive_radius`
- `ResetBridgeOutputReusable.lean` · `QuantumLearning.Reset.Output.channel_design`, `QuantumLearning.Reset.Output.state_design`
- `ResetBridgeOutputRadius.lean` · `QuantumLearning.Reset.Output.comparisons`, `QuantumLearning.Reset.Output.vanishes`
- `ResetBridgeOutputFeedbackRadius.lean` · `QuantumLearning.Reset.Output.Flexible.channel_radius`, `QuantumLearning.Reset.Output.Flexible.state_radius`
- `ResetBridgeOutputUnitGram.lean` · `QuantumLearning.Reset.Output.matrix_unit_gram`
- `ResetBridgeOutputVectorLaunch.lean` · `QuantumLearning.Reset.Output.vector_rank`
- `ResetBridgeOutputDirectDilation.lean` · `QuantumLearning.Reset.Output.direct_dilation`
- `ResetBridgeOutputPinned.lean` · `QuantumLearning.Reset.Output.pinned_gram`
- `ResetBridgeOutputRunBounds.lean` · `QuantumLearning.Reset.Output.state_run`, `QuantumLearning.Reset.Output.channel_run`
- `ResetBridgeOutputRunLimits.lean` · `QuantumLearning.Reset.Output.state_run_limit`, `QuantumLearning.Reset.Output.channel_run_limit`

### D205 · Two rotations that a single effective call cannot reproduce

**Lean** · Lines 3894–3916

Two axes of rotation give an equatorial measurement, a disk constraint for the linear response and a common witness among three angles. The same angle works at every positive repetition count.

- `StopBridgeSimulator.lean` · `Phase.Radius.obstruction_channel`
- `StopBridgeSource.lean` · `Phase.Radius.obstruction_state`
- `StopBridgeTwoRotations.lean` · `Phase.Radius.two_tester`, `Phase.Radius.plus_output`
- `StopBridgeTwoTasks.lean` · `Phase.Radius.common_lower`
- `ResetBridgeOutputSharedCircuit.lean` · `QuantumLearning.Reset.Output.common_experiment`
- `ResetBridgeOutputCommonCircuit.lean` · `QuantumLearning.Reset.Output.common_circuit`
- `ResetBridgeOutputRunBounds.lean` · `QuantumLearning.Reset.Output.state_run`, `QuantumLearning.Reset.Output.channel_run`
- `ResetBridgeOutputRunLimits.lean` · `QuantumLearning.Reset.Output.state_run_limit`, `QuantumLearning.Reset.Output.channel_run_limit`
- `ResetBridgeOutputPauliZ.lean` · `QuantumLearning.Reset.Output.exp_coordinate`, `QuantumLearning.Reset.Output.pauli_z`, `QuantumLearning.Reset.Output.turn_conj`
- `ResetBridgeOutputEquator.lean` · `QuantumLearning.Reset.Output.equator_pauli`, `QuantumLearning.Reset.Output.equator_hermitian`, `QuantumLearning.Reset.Output.equator_basis`, `QuantumLearning.Reset.Output.equator_turn`
- `ResetBridgeOutputTwoAxes.lean` · `QuantumLearning.Reset.Output.axis_vectors`, `QuantumLearning.Reset.Output.two_axes`, `QuantumLearning.Reset.Output.two_expand`
- `ResetBridgeOutputDetection.lean` · `QuantumLearning.Reset.Output.equator_unitary`, `QuantumLearning.Reset.Output.equator_eval`, `QuantumLearning.Reset.Output.align_complex`, `QuantumLearning.Reset.Output.equator_optimal`
- `ResetBridgeOutputStatistic.lean` · `QuantumLearning.Reset.Output.statistic_bound`, `QuantumLearning.Reset.Output.statistic_disk`, `QuantumLearning.Reset.Output.statistic_distance`, `QuantumLearning.Reset.Output.plus_apply`
- `ResetBridgeOutputObservable.lean` · `QuantumLearning.Reset.Output.statistic_channel`, `QuantumLearning.Reset.Output.statistic_axis`
- `ResetBridgeOutputLinearDisk.lean` · `QuantumLearning.Reset.Output.linear_disk`, `QuantumLearning.Reset.Output.simulator_disk`
- `ResetBridgeOutputDetector.lean` · `QuantumLearning.Reset.Output.detector_eval`, `QuantumLearning.Reset.Output.detector_norm`, `QuantumLearning.Reset.Output.detector_size`
- `ResetBridgeOutputTriple.lean` · `QuantumLearning.Reset.Output.triple_ball`, `QuantumLearning.Reset.Output.triple_error`
- `ResetBridgeOutputTripleSingle.lean` · `QuantumLearning.Reset.Output.triple_state`, `QuantumLearning.Reset.Output.triple_channel`
- `ResetBridgeOutputTripleMany.lean` · `QuantumLearning.Reset.Output.triple_state_many`, `QuantumLearning.Reset.Output.triple_channel_many`

### D206 · Amplification for states

**Lean** · Lines 3918–3928

A state distance bound after joint readout of independent copies.

- `StopBridgeTwoLower.lean` · `Phase.Radius.two_state_lower`
- `StopBridgeRadius.lean` · `Phase.Radius.state_radius`
- `ResetBridgeOutputStateComparison.lean` · `QuantumLearning.Reset.Output.state_identity`
- `ResetBridgeOutputEffective.lean` · `QuantumLearning.Reset.Output.thin_state`
- `ResetBridgeOutputCommonCircuit.lean` · `QuantumLearning.Reset.Output.common_circuit`
- `ResetBridgeOutputRunBounds.lean` · `QuantumLearning.Reset.Output.state_run`, `QuantumLearning.Reset.Output.channel_run`
- `ResetBridgeOutputRunLimits.lean` · `QuantumLearning.Reset.Output.state_run_limit`, `QuantumLearning.Reset.Output.channel_run_limit`

### D207 · Amplification against a unitary channel

**Lean** · Lines 3930–3931

Choice of input coherence and amplification against a specified unitary target.

- `StopBridgeNumerical.lean` · `Phase.Radius.numerical_bound`
- `StopBridgeOverlap.lean` · `Phase.Radius.unitary_overlap`
- `StopBridgeKetBra.lean` · `Phase.Radius.perfect_coherence`
- `StopBridgePoweredTest.lean` · `Phase.Radius.power_coherence`
- `StopBridgeAmplification.lean` · `Phase.Radius.channel_amplification`
- `StopBridgeTwoLower.lean` · `Phase.Radius.two_channel_lower`
- `ResetBridgeOutputChannelComparison.lean` · `QuantumLearning.Reset.Output.channel_identity`
- `ResetBridgeOutputEffective.lean` · `QuantumLearning.Reset.Output.thin_simulator`
- `ResetBridgeOutputCommonCircuit.lean` · `QuantumLearning.Reset.Output.common_circuit`
- `ResetBridgeOutputRunBounds.lean` · `QuantumLearning.Reset.Output.state_run`, `QuantumLearning.Reset.Output.channel_run`
- `ResetBridgeOutputRunLimits.lean` · `QuantumLearning.Reset.Output.state_run_limit`, `QuantumLearning.Reset.Output.channel_run_limit`

### D208 · The information and risk of a stopped measurement

**Guide** · Lines 3933–3933

Appendix heading.

### D209 · An exact directional bound

**Lean** · Lines 3935–3945

Prefix record, exact directional information, attainment and nuisance optimization.

- `StopBridgePrefix.lean` · `QuantumLearning.StopBridge.Prefix.measured_information`
- `StopBridgeNuisance.lean` · `QuantumLearning.StopBridge.Layout.precision`, `QuantumLearning.StopBridge.Layout.attaining_design`
- `StopBridgeOptimal.lean` · `QuantumLearning.StopBridge.Layout.attain`, `QuantumLearning.StopBridge.Layout.optimal`
- `StopFilterDeriv.lean` · `QuantumLearning.StopFilter.duration_zero`
- `StopFilterFisher.lean` · `QuantumLearning.StopFilter.attainment`
- `StopFilterReport.lean` · `QuantumLearning.StopFilter.mean_direction`
- `StopBridgeMeasuredComplete.lean` · `QuantumLearning.StopBridge.MeasurablePolicy.Extended.optimal`

### D210 · Computing the stopping rule without a numerical optimizer

**Lean** · Lines 3947–3970

Convex hull, edge scan, rational endpoint grouping and the three-duration example with its exact probabilities and values.

- `StopHullBuild.lean` · `QuantumLearning.StopHull.hull_spec`, `QuantumLearning.StopHull.build_cost`
- `StopHullScan.lean` · `QuantumLearning.StopHull.scan_cost`, `QuantumLearning.StopHull.total_visits`
- `StopHullScanSpec.lean` · `QuantumLearning.StopHull.scan_spec`
- `StopHullOptimal.lean` · `QuantumLearning.StopHull.solve_greatest`
- `StopHullRational.lean` · `QuantumLearning.StopHull.rational_bellman`
- `StopHullGrouped.lean` · `QuantumLearning.StopHull.rational_calls`
- `StopHullAtoms.lean` · `QuantumLearning.StopHull.visit_bound`
- `StopBridgeTriple.lean` · `QuantumLearning.StopBridge.Repeat.law124_values`, `QuantumLearning.StopBridge.Repeat.value124`, `QuantumLearning.StopBridge.Repeat.physical124`, `QuantumLearning.StopBridge.Repeat.declared124`

### D211 · Why the gain is at most logarithmic

**Lean** · Lines 3972–3998

Dyadic grouping and control of information at each scale, including the logarithmic coefficient.

- `StopTailBounds.lean` · `QuantumLearning.StopTail.odd_harmonic`, `QuantumLearning.StopTail.log_upper`
- `StopBridgeDyadJoint.lean` · `QuantumLearning.StopBridge.Dyadic.superadditive`
- `StopBridgeDyadSplit.lean` · `QuantumLearning.StopBridge.Dyadic.Readout.total_bound`
- `StopBridgeDyadCount.lean` · `QuantumLearning.StopBridge.Dyadic.Readout.dyadic`
- `StopBridgeDyadPrice.lean` · `QuantumLearning.StopBridge.Dyadic.ratio`
- `StopBridgeAllPrice.lean` · `QuantumLearning.StopBridge.Prices.all_sharp`, `QuantumLearning.StopBridge.Prices.all_asymptotic`

### D212 · A cap and an inventory of coherent durations

**Guide** · Lines 4000–4000

Appendix heading.

### D213 · Just a cap

**Lean** · Lines 4002–4017

Optimal hard cap, uniqueness and the scalar limiting ratio.

- `StopBridgeCapExact.lean` · `QuantumLearning.StopBridge.Prices.CoherenceLimit.stock_exact`, `QuantumLearning.StopBridge.Prices.CoherenceLimit.Full.exact_values`
- `StopBridgeCapUnique.lean` · `QuantumLearning.StopBridge.Prices.CoherenceLimit.physical_unique`
- `StopBridgeCapLimit.lean` · `QuantumLearning.StopBridge.Prices.CoherenceLimit.cap_supremum`, `QuantumLearning.StopBridge.Prices.CoherenceLimit.capped_exact`

### D214 · Prescribed lengths

**Lean** · Lines 4019–4027

The ordered-root expression and the gain for two distinct durations.

- `StopBridgeSorted.lean` · `QuantumLearning.StopBridge.Prices.Stock.sorted`
- `StopBridgeHarmonic.lean` · `QuantumLearning.StopBridge.Prices.fixed_upper`
- `StopBridgePair.lean` · `QuantumLearning.StopBridge.Repeat.pair_value`, `QuantumLearning.StopBridge.Repeat.pair_strict`, `QuantumLearning.StopBridge.Repeat.pair_maximizers`

### D215 · Using the remaining counts

**Lean** · Lines 4029–4050

Sampling the residual inventory without replacement and the asymptotic estimate.

- `StopBridgeSamplingCost.lean` · `QuantumLearning.StopBridge.Prices.drawStep_lower`
- `StopBridgeCrossCounts.lean` · `QuantumLearning.StopBridge.Prices.Weights.three_halves`
- `StopBridgeUniformTree.lean` · `QuantumLearning.StopBridge.Prices.Stock.inventory`
- `StopBridgeUniformOrder.lean` · `QuantumLearning.StopBridge.Prices.Stock.uniform_order`
- `StopBridgeFixedPrice.lean` · `QuantumLearning.StopBridge.Prices.fixed_sharp`, `QuantumLearning.StopBridge.Prices.fixed_asymptotic`

### D216 · Allowing the lengths to change with the results

**Lean** · Lines 4052–4078

Remaining time on each path, control of the reserve and the explicit achieving experiment.

- `StopBridgeHardBudget.lean` · `QuantumLearning.StopBridge.Prices.Budget.Allowed.cost`
- `StopBridgeAllowance.lean` · `QuantumLearning.StopBridge.Prices.Budget.Large.length_bound`, `QuantumLearning.StopBridge.Prices.Budget.Large.room`
- `StopBridgeChargeMoments.lean` · `QuantumLearning.StopBridge.Prices.Budget.charge_second`
- `StopBridgeHardPrice.lean` · `QuantumLearning.StopBridge.Prices.Budget.hard_lower`, `QuantumLearning.StopBridge.Prices.Budget.physical`
- `StopBridgeAllPrice.lean` · `QuantumLearning.StopBridge.Prices.additional_asymptotic`

### D217 · The same multiset in every run

**Lean** · Lines 4080–4116

Integer inventory, reserves, quota control and total time on every path.

- `StopBridgeReserve.lean` · `QuantumLearning.ResetInventory.Sequence.growth`
- `StopBridgeSupply.lean` · `QuantumLearning.ResetInventory.Estimates.reserved_bound`, `QuantumLearning.ResetInventory.Estimates.filler`, `QuantumLearning.ResetInventory.Sequence.filler`
- `StopBridgeRatio.lean` · `QuantumLearning.ResetInventory.Sequence.ratio`
- `StopBridgeQuota.lean` · `QuantumLearning.ResetInventory.Sequence.original_quota`, `QuantumLearning.ResetInventory.tailBound_limit`
- `StopBridgeGlobalStock.lean` · `QuantumLearning.StopBridge.Circle.legal_stock`

### D218 · An initially unknown angle

**Lean** · Lines 4118–4130

Integrated circular information, the risk lower bound and the fixed inventory.

- `StopBridgeBayes.lean` · `QuantumLearning.StopBridge.Circle.Model.periodic_information`, `QuantumLearning.StopBridge.Circle.Model.bayes_lower`, `QuantumLearning.StopBridge.Circle.Model.worst_lower`
- `StopBridgeCircleRisk.lean` · `QuantumLearning.StopBridge.Circle.Guarantees.minimax_bound`
- `StopBridgeGlobalStock.lean` · `QuantumLearning.StopBridge.Circle.angular_gain`, `QuantumLearning.StopBridge.Circle.chord_gain`

### D219 · An initial observation

**Lean** · Lines 4132–4137

Pilot localization, phase radius and exceptional risk.

- `StopBridgePilot.lean` · `QuantumLearning.StopBridge.Circle.pilot_tail`
- `StopBridgePilotRate.lean` · `QuantumLearning.StopBridge.Circle.Stage.pilot`, `QuantumLearning.StopBridge.Circle.Stage.radius_bound`
- `StopBridgeWithPilot.lean` · `QuantumLearning.StopBridge.Circle.Stage.withPilot`

### D220 · Declared blocks

**Lean** · Lines 4139–4140

Declared readout and its circular risk, including the initial observation.

- `StopBridgeDeclaredRisk.lean` · `QuantumLearning.StopBridge.Circle.Stage.declared_guarantee`, `QuantumLearning.StopBridge.Circle.Stage.declared_risk`
- `StopBridgeRiskSqueeze.lean` · `QuantumLearning.StopBridge.Circle.declared_asymptotic`

### D221 · Stopped blocks

**Lean** · Lines 4142–4159

Stopped amplitude recurrence, error of the complete experiment and the two asymptotic rates.

- `StopBridgeCarryMoments.lean` · `QuantumLearning.StopBridge.Circle.Carry.first`, `QuantumLearning.StopBridge.Circle.Carry.second_formula`
- `StopBridgeCarryBounds.lean` · `QuantumLearning.StopBridge.Circle.Carry.pair_bound`, `QuantumLearning.StopBridge.Circle.Carry.Y_bound`
- `StopBridgeStoppedRisk.lean` · `QuantumLearning.StopBridge.Circle.Stage.stopped_guarantee`, `QuantumLearning.StopBridge.Circle.Stage.stopped_risk`
- `StopBridgeRiskSqueeze.lean` · `QuantumLearning.StopBridge.Circle.stopped_asymptotic`
- `StopBridgeGlobal.lean` · `QuantumLearning.StopBridge.Circle.both_rates`
- `StopBridgeControlsGlobal.lean` · `QuantumLearning.StopBridge.Circle.Controls.global_price`

### D222 · A two-state recursion for binary decisions

**Guide** · Lines 4161–4161

Appendix heading.

### D223 · Which pairs can a block return?

**Lean** · Lines 4163–4170

The Gram states with nonnegative overlap, orthogonal outcomes and implementation by isometry.

- `GatePairGram.lean` · `QuantumLearning.GatePair.Gram.split_of_le`
- `GatePairQubit.lean` · `QuantumLearning.GatePair.Gram.Realizes.encode`
- `GatePairFrame.lean` · `QuantumLearning.GatePair.extended_iso`
- `GatePairSplit.lean` · `QuantumLearning.GatePair.Plan.splitter`

### D224 · One gate

**Lean** · Lines 4172–4182

Attaining the one-use angle, with phases and zero-amplitude branches.

- `GatePairAngle.lean` · `QuantumLearning.GatePair.Gate.angle_min`, `QuantumLearning.GatePair.Gate.purify`
- `GatePairGeometry.lean` · `QuantumLearning.GatePair.Frame.clipped`
- `GatePairCall.lean` · `QuantumLearning.GatePair.Gate.encode`, `QuantumLearning.GatePair.Gate.attain`, `QuantumLearning.GatePair.Gate.instrument`

### D225 · A fresh block

**Lean** · Lines 4184–4191

Continuation and ending pairs for a fresh block and their sequential realization.

- `GatePairTail.lean` · `QuantumLearning.GatePair.tail_split`, `QuantumLearning.GatePair.tail_bounds`
- `GatePairLower.lean` · `QuantumLearning.GatePair.Gate.optimal`
- `GatePairCircuit.lean` · `QuantumLearning.GatePair.assemble`, `QuantumLearning.GatePair.Plan.realizable`
- `GatePairTree.lean` · `QuantumLearning.GatePair.Good.next`

### D226 · Why a qubit simulates a general positive test

**Lean** · Lines 4193–4213

Purified sums at each duration and the hybrid estimate that permits a qubit simulation of an independently normalized test.

- `GatePairHybrid.lean` · `QuantumLearning.GatePair.hybrid`
- `GatePairMarginal.lean` · `QuantumLearning.GatePair.Test.reach_update`
- `GatePairComparison.lean` · `QuantumLearning.GatePair.Test.simulated`
- `GatePairSimulation.lean` · `QuantumLearning.GatePair.simulate`, `QuantumLearning.GatePair.Simulates.readout`
- `GatePairConverse.lean` · `QuantumLearning.GatePair.Circuit.normalized`, `QuantumLearning.GatePair.Plan.tester`
- `ResetBridgeBench.lean` · `QuantumLearning.GatePair.Bench.positive_kraus`

### D227 · What can be kept across a reset?

**Lean** · Lines 4215–4234

The Gram product with the stored pair, conversion to posteriors and feasibility of the split including classical resets.

- `GatePairProducts.lean` · `QuantumLearning.GatePair.Gram.Realizes.schur`, `QuantumLearning.GatePair.Gram.Split.instrument`
- `GatePairWeights.lean` · `QuantumLearning.GatePair.Gram.keep_scale`, `QuantumLearning.GatePair.Gram.erase_common`
- `GatePairInstrument.lean` · `QuantumLearning.GatePair.Gram.Operation.relaxed`, `QuantumLearning.GatePair.Gram.Parts.operation`
- `GatePairDecision.lean` · `QuantumLearning.GatePair.Gram.posteriors`
- `ResetBridgeRecursion.lean` · `QuantumLearning.GatePair.Tree.storage`

### D228 · Why three labels suffice

**Lean** · Lines 4236–4237

Even a continuous distribution of instructions on a finite measure space cannot do better than three labels. This holds with either kind of storage, including an instruction of zero weight.

- `GatePairDependence.lean` · `QuantumLearning.GatePair.Gram.remove`
- `GatePairThree.lean` · `QuantumLearning.GatePair.Gram.Family.three`
- `ResetBridgeGram.lean` · `QuantumLearning.GatePair.Gram.compact_mass`
- `ResetBridgeGraph.lean` · `QuantumLearning.GatePair.Tree.attains`
- `ResetBridgeRecursion.lean` · `QuantumLearning.GatePair.Tree.recursion`
- `PaperAuditMMixtures.lean` · `QuantumLearning.PaperAudit.Middle.Instructions.upper_semicontinuous`, `QuantumLearning.PaperAudit.Middle.Instructions.mixture_bound`, `QuantumLearning.PaperAudit.Middle.Instructions.three_labels`

### D229 · A specified duration

**Lean** · Lines 4239–4248

Minimum overlap for a specified block length, composition of declared blocks and perfect discrimination.

- `GatePairFactor.lean` · `QuantumLearning.GatePair.unbroken_step`
- `GatePairDeclared.lean` · `QuantumLearning.GatePair.Plan.declared_score`
- `ResetBridgeDeclaration.lean` · `QuantumLearning.GatePair.Tree.overlap_minimum`, `QuantumLearning.GatePair.Tree.declared_contrast`
- `ResetBridgePerfect.lean` · `QuantumLearning.GatePair.Tree.perfect_iff`
- `ResetBridgeLab.lean` · `QuantumLearning.GatePair.Setup.optimal_declared`

### D230 · The optimal continuation probability with three calls

**Lean** · Lines 4250–4285

Exact and limiting three-call tradeoffs including the choice of continuation probability.

- `ResetBridgeWindowPath.lean` · `QuantumLearning.GatePair.Window.path_split`
- `ResetBridgeBinaryMaximum.lean` · `QuantumLearning.GatePair.Window.root_maximum`
- `ResetBridgeThreeExact.lean` · `QuantumLearning.GatePair.Three.maximum`, `QuantumLearning.GatePair.Three.perfect`
- `ResetBridgeLimitUnique.lean` · `QuantumLearning.GatePair.Three.limiting_maximum`
- `ResetBridgeMaximizers.lean` · `QuantumLearning.GatePair.Three.Candidate.best_parameters`
- `ResetBridgeSmallLimit.lean` · `QuantumLearning.GatePair.Three.optimum_limit`
- `ResetBridgeTangentDecimal.lean` · `QuantumLearning.GatePair.Three.refined_root`, `QuantumLearning.GatePair.Three.probability_decimal`, `QuantumLearning.GatePair.Three.coefficient_decimal`
- `ResetBridgeFiniteExact.lean` · `QuantumLearning.GatePair.Three.FiniteTest.calibration`, `QuantumLearning.GatePair.Three.FiniteTest.scaled_finite`
- `ResetBridgeFiniteReport.lean` · `QuantumLearning.GatePair.Three.FiniteTest.size`, `QuantumLearning.GatePair.Three.FiniteTest.validated`, `QuantumLearning.GatePair.Three.FiniteTest.reported_bounds`, `QuantumLearning.GatePair.Three.FiniteTest.sharpest_row`
- `PaperAuditMTangent.lean` · `QuantumLearning.PaperAudit.Middle.Tangent.weighted_square`, `QuantumLearning.PaperAudit.Middle.Tangent.envelope_equality`, `QuantumLearning.PaperAudit.Middle.Tangent.quarter_strict`, `QuantumLearning.PaperAudit.Middle.Tangent.late_tangent`, `QuantumLearning.PaperAudit.Middle.Tangent.optimizer`, `QuantumLearning.PaperAudit.Middle.Tangent.derivative_decreases`, `QuantumLearning.PaperAudit.Middle.Tangent.phi_concave`, `QuantumLearning.PaperAudit.Middle.Tangent.intercept_increases`, `QuantumLearning.PaperAudit.Middle.Tangent.intercept_bracket`, `QuantumLearning.PaperAudit.Middle.Tangent.slope_three`, `QuantumLearning.PaperAudit.Middle.Tangent.strict_tangent`, `QuantumLearning.PaperAudit.Middle.Tangent.perspective`

### D231 · An isolated qubit can help with a decision

**Lean** · Lines 4287–4305

The signed gate, legal orders and the operational six-way example.

- `ResetBridgeSymmetricGate.lean` · `QuantumLearning.GatePair.Gate.signed_angle`
- `ResetBridgeRepeatedPhase.lean` · `QuantumLearning.GatePair.Gap.Check.sixOrders_tree`
- `ResetBridgeSixLists.lean` · `QuantumLearning.GatePair.Gap.Check.order_spec`, `QuantumLearning.GatePair.Gap.Check.inventory`
- `ResetBridgeGap.lean` · `QuantumLearning.GatePair.Gap.Check.six_order_experiment`

### D232 · Attaining the lower bound

**Lean** · Lines 4307–4333

Retained pair, two conditional signs and the attained strict lower bound.

- `ResetBridgePosteriors.lean` · `QuantumLearning.GatePair.Tree.measure_signs`
- `ResetBridgeContinue.lean` · `QuantumLearning.GatePair.Gap.Check.Row.attain`
- `ResetBridgeRowReturns.lean` · `QuantumLearning.GatePair.Gap.Check.low_score`, `QuantumLearning.GatePair.Gap.Check.high_score`, `QuantumLearning.GatePair.Gap.Check.middle_score`
- `ResetBridgeShares.lean` · `QuantumLearning.GatePair.Gap.Check.total_floor`
- `ResetBridgeSeparation.lean` · `QuantumLearning.GatePair.Gap.Check.archive`

### D233 · Bounding every strategy with classical carry

**Lean** · Lines 4335–4369

Plane inequalities, conditional reweighting, the idealized classical comparison and control of the sign term.

- `ResetBridgeReweight.lean` · `QuantumLearning.GatePair.Tree.reweight`
- `ResetBridgePlanes.lean` · `QuantumLearning.GatePair.Gap.Face.lift`, `QuantumLearning.GatePair.Gap.Face.sign`
- `ResetBridgeDual.lean` · `QuantumLearning.GatePair.Gap.Face.Tangent.chain`
- `ResetBridgeLorentz.lean` · `QuantumLearning.GatePair.Gap.trace_bound`
- `ResetBridgeQuadratic.lean` · `QuantumLearning.GatePair.Gap.quadratic_max`
- `ResetBridgeSpread.lean` · `QuantumLearning.GatePair.Gap.Face.block_extra`

### D234 · Three calls

**Lean** · Lines 4371–4385

Classical bound after the first three calls and its comparison with the archive experiment.

- `ResetBridgeFixedPlane.lean` · `QuantumLearning.GatePair.Gap.Face.Bound.series`
- `ResetBridgeMarker.lean` · `QuantumLearning.GatePair.Gap.marker_plane`
- `ResetBridgeParent.lean` · `QuantumLearning.GatePair.Gap.Check.fitsP`
- `ResetBridgeCeiling.lean` · `QuantumLearning.GatePair.Gap.Check.classical`
- `ResetBridgeGap.lean` · `QuantumLearning.GatePair.Gap.Check.physical_gap`

### D235 · Covering the continuum of priors

**Lean** · Lines 4387–4388

Rational support inequalities across every interval of priors. The optimizer only supplied candidate slopes.

- `ResetBridgeRationalFaces.lean` · `QuantumLearning.GatePair.Gap.Check.Cost.dual_iff`, `QuantumLearning.GatePair.Gap.Check.Cost.charge_le`
- `ResetBridgeRows.lean` · `QuantumLearning.GatePair.Gap.Check.Row.Covers.bound`
- `ResetBridgePanelsL.lean` · `QuantumLearning.GatePair.Gap.Check.boundL`
- `ResetBridgePanelsH.lean` · `QuantumLearning.GatePair.Gap.Check.boundH`
- `ResetBridgePanelsC.lean` · `QuantumLearning.GatePair.Gap.Check.boundC`
- `ResetBridgePanelsP.lean` · `QuantumLearning.GatePair.Gap.Check.boundP`

### D236 · Finite binary contrast and the size of the gain

**Guide** · Lines 4390–4390

Appendix heading.

### D237 · A comparison with the phase information

**Guide** · Lines 4392–4394

Introduction to the comparison between phase information and binary advantage.

- `ResetBridgeLower.lean` · `QuantumLearning.GatePair.Tree.stopping_bounds`
- `ResetBridgePerformance.lean` · `QuantumLearning.GatePair.Setup.profile`

### D238 · An upper bound

**Lean** · Lines 4396–4397

Continuous interpolation of each unitary and the uniform upper bound in terms of angle.

- `ResetBridgeInterpolation.lean` · `QuantumLearning.GatePair.Plan.Series.permitted`, `QuantumLearning.GatePair.Plan.Series.speed`
- `ResetBridgeArc.lean` · `QuantumLearning.GatePair.Plane.angular`, `QuantumLearning.GatePair.Plane.unit_arc`
- `ResetBridgeContinuation.lean` · `QuantumLearning.GatePair.Plane.lifted_arc`
- `ResetBridgeKernelBound.lean` · `QuantumLearning.GatePair.Tree.upper_kernel`, `QuantumLearning.GatePair.Tree.sine_upper`

### D239 · How to keep rare endings informative

**Lean** · Lines 4399–4406

Cutoff for the weak-contrast construction and the handling of late, rare outcomes.

- `ResetBridgeThreshold.lean` · `QuantumLearning.GatePair.Menu.Law.threshold`
- `ResetBridgeCutoff.lean` · `QuantumLearning.GatePair.Menu.Law.cutoff`
- `ResetBridgeGain.lean` · `QuantumLearning.GatePair.Gram.weak_gain`

### D240 · An exact common law of the durations

**Lean** · Lines 4408–4420

Realizing the same duration law under both hypotheses and retaining the truncated signal.

- `ResetBridgeDistribution.lean` · `QuantumLearning.GatePair.Menu.attains`
- `ResetBridgeMean.lean` · `QuantumLearning.GatePair.Gram.base_rotate`
- `ResetBridgeCharge.lean` · `QuantumLearning.GatePair.Menu.Law.read_at`
- `ResetBridgeRoutes.lean` · `QuantumLearning.GatePair.Tree.combine`

### D241 · Combining the blocks

**Lean** · Lines 4422–4441

Composition over fresh blocks, the lower estimate and the constant in the comparison.

- `ResetBridgeMoments.lean` · `QuantumLearning.GatePair.Tree.Routes.join`, `QuantumLearning.GatePair.Tree.designed`
- `ResetBridgeLower.lean` · `QuantumLearning.GatePair.Tree.Routes.weak`, `QuantumLearning.GatePair.Tree.stopping_bounds`

### D242 · An upper bound uniform in all the individual gates

**Lean** · Lines 4443–4468

Uniform bounds for nonidentical widths and a comparison with the best declared list.

- `ResetBridgePrice.lean` · `QuantumLearning.GatePair.Envelope.Parameters.factor_cost`
- `ResetBridgeCosts.lean` · `QuantumLearning.GatePair.Envelope.Parameters.information`
- `ResetBridgeVarying.lean` · `QuantumLearning.GatePair.Tree.varying`
- `ResetBridgeDecay.lean` · `QuantumLearning.GatePair.Tree.declared_bounds`
- `ResetBridgeQuotient.lean` · `QuantumLearning.GatePair.Tree.ratio_finite`

### D243 · A bound at nonvanishing contrast

**Lean** · Lines 4470–4494

Lost survival weight, an exponential tilt and the bound for a nonvanishing signal.

- `ResetBridgeDeficit.lean` · `QuantumLearning.GatePair.Plan.deficit`
- `ResetBridgeTilt.lean` · `QuantumLearning.GatePair.Envelope.Parameters.charged`
- `ResetBridgeExponential.lean` · `QuantumLearning.GatePair.Envelope.Parameters.exponential`

### D244 · Controlling the cost of one unusually long block

**Lean** · Lines 4496–4509

Comparison in the presence of a long block and the uniform limit superior.

- `ResetBridgeProfile.lean` · `QuantumLearning.GatePair.Tree.profile_estimate`
- `ResetBridgeTariff.lean` · `QuantumLearning.GatePair.Tree.ratio_bound_limit`
- `ResetBridgeProfileLimit.lean` · `QuantumLearning.GatePair.Tree.profile_limsup`
- `ResetBridgePerformance.lean` · `QuantumLearning.GatePair.Setup.profile`

### D245 · Attaining the limiting curve with one repeated phase

**Lean** · Lines 4511–4521

For any positive tolerance, all sufficiently large budgets admit a pair of arbitrarily close phases with the same prescribed lengths. A declared strategy stays within that tolerance above guessing, even with a quantum archive. A qubit strategy that decides when to stop can be within that tolerance of certainty, keeping only classical records across resets. The pair varies with the budget.

- `ResetBridgeInventoryLimit.lean` · `QuantumLearning.ResetInventory.canonical`
- `ResetBridgeEndpoints.lean` · `QuantumLearning.GatePair.Endpoint.sum_survival`
- `ResetBridgeEndpointCombine.lean` · `QuantumLearning.GatePair.Endpoint.Slots.combine`
- `ResetBridgeOnTime.lean` · `QuantumLearning.GatePair.Endpoint.finite_lower`
- `ResetBridgeSimultaneous.lean` · `QuantumLearning.GatePair.Endpoint.simultaneous`
- `ResetBridgeSupremalRatio.lean` · `QuantumLearning.GatePair.Tree.supremal_ratio`
- `ResetBridgeOperationalRatio.lean` · `QuantumLearning.GatePair.Setup.supremal_ratio`
- `PaperAuditDurationCurve.lean` · `QuantumLearning.PaperAudit.Durations.curve_limit`, `QuantumLearning.PaperAudit.Durations.declared_limit`
- `PaperAuditDurationDecision.lean` · `QuantumLearning.PaperAudit.Durations.gap`
- `ResetBridgePerformance.lean` · `QuantumLearning.GatePair.Setup.simultaneous`, `QuantumLearning.GatePair.Setup.repeated_permutations`

### D246 · The finite-process learning bounds

**Guide** · Lines 4523–4523

Appendix heading.

### D247 · A scalar distribution for the block estimator

**Guide** · Lines 4525–4527

The protocol has no input giving the spectrum or rank of the state.

- `LearnBridgePlan.lean` · `QuantumLearning.Block.Learn.directional_plan`

### D248 · The first measurement

**Lean** · Lines 4529–4536

Nested column spaces, their orthogonal increments and the normalized first measurement.

- `LearnBridgeLayers.lean` · `QuantumLearning.Block.Learn.Covers.initial`, `QuantumLearning.Block.Learn.Covers.terminal`, `QuantumLearning.Block.Learn.Covers.layer`
- `LearnBridgeGaussianSupport.lean` · `QuantumLearning.Block.Learn.levels_cover`
- `LearnBridgeReadout.lean` · `QuantumLearning.Block.Learn.Readout.prob_total`

### D249 · The distribution of the index

**Lean** · Lines 4538–4554

Count the words reaching each layer, then bound the tail and exponential moment of its index.

- `LearnBridgeLeading.lean` · `QuantumLearning.Block.Learn.level_strict`, `QuantumLearning.Block.Learn.determined`, `QuantumLearning.Block.Learn.block_zero`
- `LearnBridgeRows.lean` · `QuantumLearning.Block.Learn.Covers.diagonal_tail`, `QuantumLearning.Block.Learn.Covers.tail`, `QuantumLearning.Block.Learn.Covers.row_bound`
- `LearnBridgeRowMoments.lean` · `QuantumLearning.Block.Learn.row_mgf`

### D250 · A scalar law for the second measurement

**Lean** · Lines 4556–4574

For each layer and each measurable set of directions the two estimators have the same matrix integral. This verifies the conditional mean used in the article.

- `LearnBridgeSphere.lean` · `QuantumLearning.Block.Learn.directional_law`
- `LearnBridgeKernelMoments.lean` · `QuantumLearning.Block.Learn.mixture_moments`
- `LearnBridgeBetaLaw.lean` · `QuantumLearning.Block.Learn.conditional_beta`
- `LearnBridgeUnbiased.lean` · `QuantumLearning.Block.Learn.unbiased_angle`
- `LearnBridgeExpectation.lean` · `QuantumLearning.Block.Learn.unitEstimator_unbiased`
- `PaperAuditMGaussian.lean` · `QuantumLearning.PaperAudit.Middle.Gaussian.conditional_estimator`, `QuantumLearning.PaperAudit.Middle.Gaussian.directional_mass`, `QuantumLearning.PaperAudit.Middle.Gaussian.directional_first`
- `PaperAuditMRadial.lean` · `QuantumLearning.PaperAudit.Middle.Gaussian.conditional_radius`, `QuantumLearning.PaperAudit.Middle.Gaussian.radial_transform`

### D251 · Uniform accuracy

**Lean** · Lines 4576–4586

Exponential moments on both sides and the directional tail bound over independent blocks.

- `LearnBridgeLaw.lean` · `QuantumLearning.Block.Learn.reportLaw_mgf`
- `LearnBridgeRepeat.lean` · `QuantumLearning.Block.Learn.Readout.product_mgf`, `QuantumLearning.Block.Learn.Readout.score_tail`
- `LearnBridgeTail.lean` · `QuantumLearning.Block.Learn.directional_tail`

### D252 · A finite measurement chosen before the state is known

**Lean** · Lines 4588–4595

A finite readout fixed before data collection, the net, uniform relative bound and integer rounding.

- `LearnBridgeAngularQuadrature.lean` · `QuantumLearning.Block.Learn.exact_readout`
- `LearnBridgeFiniteDirection.lean` · `QuantumLearning.Block.Learn.finite_directional`
- `LearnBridgeNet.lean` · `QuantumLearning.Block.Learn.packed_size`, `QuantumLearning.Block.Learn.unit_net`
- `LearnBridgeRelative.lean` · `QuantumLearning.Block.Learn.relative_net`
- `LearnBridgeBudget.lean` · `QuantumLearning.Block.Learn.uniform_tail`
- `LearnBridgeRounding.lean` · `QuantumLearning.Block.Learn.count_bound`
- `LearnBridgeAccurate.lean` · `QuantumLearning.Block.Learn.accurate_readout`

### D253 · Returning a physical process

**Lean** · Lines 4597–4602

Tester norm, compactness of physical processes and the nearest feasible report.

- `LearnBridgeTransfer.lean` · `QuantumLearning.Block.Learn.all_tests`, `QuantumLearning.Block.Learn.all_effects`
- `LearnBridgeProjection.lean` · `QuantumLearning.Block.Learn.compact_physical`, `QuantumLearning.Block.Learn.nearest_exists`, `QuantumLearning.Block.Learn.nearest_bound`
- `ResetBridgeFiniteDistance.lean` · `QuantumLearning.Reset.FinitePorts.Corresponds.distance`
- `ResetBridgeFinitePhysical.lean` · `QuantumLearning.Reset.FinitePorts.forecast_iff`
- `ResetBridgeLearnNorm.lean` · `QuantumLearning.Reset.Learning.norm_formula`, `QuantumLearning.Reset.Learning.binary_attains`
- `ResetBridgeLearnConvex.lean` · `QuantumLearning.Reset.Learning.physical_convex`
- `BlockMetric.lean` · `QuantumLearning.Block.Last.Earlier.dist_eq_zero_iff`

### D254 · An information bound using exchanges

**Lean** · Lines 4604–4617

Score identities, spectral truncation and the high-eigenvalue rank bound.

- `BlockCoordinates.lean` · `QuantumLearning.Block.Coordinates.canonical`, `QuantumLearning.Block.Coordinates.parseval`
- `BlockSpectrum.lean` · `QuantumLearning.Block.score_pairing`, `QuantumLearning.Block.score_mass`
- `BlockCut.lean` · `QuantumLearning.Block.branch_estimate`
- `BlockFisher.lean` · `QuantumLearning.Block.Tester.fisher_eq`, `QuantumLearning.Block.Tester.fisher_le`

### D255 · A projection on one site

**Lean** · Lines 4619–4639

The extra register, swaps, projection identities and operator bound.

- `Exchange.lean` · `QuantumLearning.Exchange.partial_trace_identity`
- `BlockSwap.lean` · `QuantumLearning.Block.exchange`, `QuantumLearning.Block.norm_swap`
- `BlockTensor.lean` · `QuantumLearning.Block.Wires.sandwich_triple`
- `BlockTester.lean` · `QuantumLearning.Block.Tester.weighted`

### D256 · Where temporal order enters

**Lean** · Lines 4641–4660

Temporal order cancels cross terms. The resulting trace bound is summed over blocks, including early termination.

- `BlockHistory.lean` · `QuantumLearning.Block.Tester.Flow.cut`
- `BlockCausal.lean` · `QuantumLearning.Block.Tester.arbitrary_insertions`, `QuantumLearning.Block.Tester.mixed_swap_zero`
- `BlockAverages.lean` · `QuantumLearning.Block.Tester.crosscancel`, `QuantumLearning.Block.Tester.limitedFI`
- `BlockStoppingBound.lean` · `QuantumLearning.Block.Last.BlockRun.fisher_expected`
- `BlockAdaptive.lean` · `QuantumLearning.Block.Last.Protocol.sample_bound`
- `BlockTradeoff.lean` · `QuantumLearning.Block.Last.Scheme.tradeoff`

### D257 · A second bound and conversion to a probability guarantee

**Lean** · Lines 4662–4669

Purified tangent bound without the length restriction and the sum of diagonal terms.

- `BlockUncut.lean` · `QuantumLearning.Block.Coherent.uncut_live`, `QuantumLearning.Block.Coherent.diagonal`
- `BlockCoherentRun.lean` · `QuantumLearning.Block.Last.BlockRun.coherent`
- `ResetBridgeFiniteJointLower.lean` · `QuantumLearning.Reset.FinitePorts.Independent.lower`
- `ResetBridgeFiniteJointIntegral.lean` · `QuantumLearning.Reset.FinitePorts.JointMeasure.unrestricted`

### D258 · From Fisher trace to operational error

**Lean** · Lines 4671–4700

Prior information, clipping, trace loss and conversion of a high-probability estimate to a Bayesian bound.

- `ResetBridgePriorTail.lean` · `QuantumLearning.Reset.CosinePrior.tail`
- `ResetBridgePriorExactEnergy.lean` · `QuantumLearning.Reset.CosinePrior.exact_information`
- `ResetBridgePriorJointRecords.lean` · `QuantumLearning.Reset.CosinePrior.bayes_joint`
- `ResetBridgePriorMeasurable.lean` · `QuantumLearning.Reset.CosinePrior.Measured.vanTrees`
- `ResetBridgePriorProjection.lean` · `QuantumLearning.Reset.CosinePrior.Criterion.projected_trace`
- `ResetBridgePriorMinimax.lean` · `QuantumLearning.Reset.CosinePrior.minimax`
- `ResetBridgePriorTraceInfo.lean` · `QuantumLearning.Reset.CosinePrior.traceInformation_bound`

### D259 · Calibration for a family of later experiments

**Guide** · Lines 4702–4702

Appendix heading.

### D260 · Rescaling the coherence and adding information

**Lean** · Lines 4704–4720

Rescaling the two arms, adding conditional information and the specialized tensor-state estimate.

- `ResetBridgeReusePhase.lean` · `QuantumLearning.Reset.Reuse.phase_segment`, `QuantumLearning.Reset.Reuse.proxy_phase`
- `ResetBridgeReuseOne.lean` · `QuantumLearning.Reset.Reuse.proxy_one`
- `ResetBridgeReuseBlock.lean` · `QuantumLearning.Reset.Reuse.block_info`
- `ResetBridgeReuseVisit.lean` · `QuantumLearning.Reset.Reuse.Paths.local_bound`
- `ResetBridgeReuseState.lean` · `QuantumLearning.Reset.Reuse.state_info`
- `ResetBridgeReuseStateBound.lean` · `QuantumLearning.Reset.Reuse.list_segment`

### D261 · Simultaneous calibration in two stages

**Lean** · Lines 4722–4724

The real affine parameter space and its dimension, with the zero-dimensional case separated.

- `ResetBridgeFitDimension.lean` · `QuantumLearning.Reset.Reuse.Fit.affine_dimension`
- `ResetBridgeFitSpace.lean` · `QuantumLearning.Reset.Reuse.Fit.compact_processes`

### D262 · Choosing the settings

**Lean** · Lines 4726–4736

Volumetric design by determinant exchange, the two families of rows and the number of selected settings.

- `ResetBridgeDesignExchange.lean` · `QuantumLearning.Reset.Reuse.Design.exchange`
- `ResetBridgeDesignBasis.lean` · `QuantumLearning.Reset.Reuse.Design.seed`
- `ResetBridgeFitRows.lean` · `QuantumLearning.Reset.Reuse.Fit.real_design`
- `ResetBridgeFitAxes.lean` · `QuantumLearning.Reset.Reuse.Fit.complex_design`

### D263 · One-copy rates

**Lean** · Lines 4738–4772

Signed reports, second moments, contraction of the mean intervals and the bound on one-copy information.

- `ResetBridgeFitRetain.lean` · `QuantumLearning.Reset.Reuse.Fit.pair_mean`
- `ResetBridgeFitHalfScore.lean` · `QuantumLearning.Reset.Reuse.Fit.jOne_small`
- `ResetBridgeFitRealStage.lean` · `QuantumLearning.Reset.Reuse.Fit.real_stage`
- `ResetBridgeFitDyadic.lean` · `QuantumLearning.Reset.Reuse.Fit.real_dyadic`

### D264 · Coherence at a chosen length

**Lean** · Lines 4774–4802

Power measurements, phase ambiguity and a confidence region at the requested coherence length.

- `ResetBridgeFitPowers.lean` · `QuantumLearning.Reset.Reuse.Fit.unwrap_unit`
- `ResetBridgeFitUnwrap.lean` · `QuantumLearning.Reset.Reuse.Fit.unwrap`
- `ResetBridgeFitPhaseError.lean` · `QuantumLearning.Reset.Reuse.Fit.enough_phase`
- `ResetBridgeFitPhaseStage.lean` · `QuantumLearning.Reset.Reuse.Fit.phase_stage`
- `ResetBridgeFitDoubling.lean` · `QuantumLearning.Reset.Reuse.Fit.phase_dyadic`
- `ResetBridgeFitR.lean` · `QuantumLearning.Reset.Reuse.Fit.R_small`

### D265 · Choosing the scales before knowing the schedule

**Lean** · Lines 4804–4812

Dyadic allocation before the future request, total budget, and simultaneous calibrated predictions.

- `ResetBridgeFitScale.lean` · `QuantumLearning.Reset.Reuse.Fit.dyadic_scale`
- `ResetBridgeFitCost.lean` · `QuantumLearning.Reset.Reuse.Fit.total_affordable`, `QuantumLearning.Reset.Reuse.Fit.scale_proxy`
- `ResetBridgeFitAccuracy.lean` · `QuantumLearning.Reset.Reuse.Fit.accurate_model`
- `ResetBridgeFitAll.lean` · `QuantumLearning.Reset.Reuse.Fit.all_schedules`
- `ResetBridgeFitStateOnly.lean` · `QuantumLearning.Reset.Reuse.Fit.states_only`

### D266 · Arbitrary classical records

**Lean** · Lines 4814–4815

Reduction of measurable records with correct behavior for unused slots and variable durations.

- `ResetBridgeRecordRecovery.lean` · `QuantumLearning.Reset.Reuse.Records.Choi.density`, `QuantumLearning.Reset.Reuse.Records.Choi.reduce`
- `ResetBridgeRecordRawStage.lean` · `QuantumLearning.Reset.Reuse.Records.RawTest.actual`
- `ResetBridgePredictUniform.lean` · `QuantumLearning.Reset.CalibrationDecisions.uniform_variation`
- `ResetBridgeRenewBroad.lean` · `QuantumLearning.Reset.Renewal.broad_segment`

### D267 · Separate tests for rates and phases

**Lean** · Lines 4817–4838

The event and phase tests, and combination of their costs for the list.

- `ResetBridgeObstructDecision.lean` · `QuantumLearning.Reset.Reuse.Compete.decision_sq`
- `ResetBridgeObstructRate.lean` · `QuantumLearning.Reset.Reuse.Compete.Strategy.rate_obstruction`
- `ResetBridgeObstructPhaseCost.lean` · `QuantumLearning.Reset.Reuse.Compete.Strategy.phase_advantage`
- `ResetBridgeReuseWeight.lean` · `QuantumLearning.Reset.Reuse.two_costs`
- `ResetBridgeReuseFixed.lean` · `QuantumLearning.Reset.Reuse.fixed_lower`

### D268 · Which continuous models admit a finite calibration?

**Guide** · Lines 4840–4840

Appendix heading.

### D269 · A uniform tail and a necessary condition

**Lean** · Lines 4842–4849

Purification, the summable tail and total boundedness in the operational pseudometric.

- `LearnBridgeSeriesTail.lean` · `QuantumLearning.Control.factorial_tail`, `QuantumLearning.Control.norm_tail`
- `LearnBridgeDysonDistance.lean` · `QuantumLearning.Control.dyson_truncation`, `QuantumLearning.Control.dyson_inverse`, `QuantumLearning.Control.dyson_zero`
- `LearnBridgeMomentCompact.lean` · `QuantumLearning.Control.compact_iff_covered`
- `LearnBridgeCompactEquivalence.lean` · `QuantumLearning.Control.compact_equivalence`

### D270 · Measurement records

**Lean** · Lines 4851–4852

Purifying finite feedback and reducing instruments while comparing two fixed processes.

- `LearnBridgeSpinPurify.lean` · `QuantumLearning.Control.Spin.Plan.purifies`
- `LearnBridgeRecordReduction.lean` · `QuantumLearning.Control.Feedback.Tree.reduce`
- `LearnBridgeChoiRecovery.lean` · `QuantumLearning.Control.Feedback.Choi.Process.recover`, `QuantumLearning.Control.Feedback.Choi.Process.response_integral`, `QuantumLearning.Control.Feedback.Choi.Process.joint_effect`
- `LearnBridgeChoiFeedback.lean` · `QuantumLearning.Control.Feedback.choi_reduction`
- `LearnBridgeFeedbackDistance.lean` · `QuantumLearning.Control.Feedback.event_metric`
- `LearnBridgeSeqMatrices.lean` · `QuantumLearning.Control.Cq.Subsequence.Half.uniform`
- `LearnBridgeSeqMatrixLimit.lean` · `QuantumLearning.Control.Cq.Subsequence.Half.additive`, `QuantumLearning.Control.Cq.Subsequence.Half.limit`
- `LearnBridgeSeqComplete.lean` · `QuantumLearning.Control.Cq.Subsequence.Half.total`, `QuantumLearning.Control.Cq.Subsequence.Half.convergence`
- `LearnBridgeSeqIntegrated.lean` · `QuantumLearning.Control.Cq.Subsequence.Half.integrated`
- `LearnBridgeSeqControl.lean` · `QuantumLearning.Control.Subsequence.fixed_policies`

### D271 · One fixed policy on a sequence of models

**Lean** · Lines 4854–4859

A common subsequence for every fixed finite policy, including classical records and a retained quantum system. The stationary-field proof passes the convergence through each Wick product, the full output and the adaptive session.

- `LearnBridgeWeakDiagonal.lean` · `QuantumLearning.Calibration.Subsequence.diagonal`
- `LearnBridgeSeqMoments.lean` · `QuantumLearning.Control.Subsequence.extract`
- `LearnBridgeSeqObserved.lean` · `QuantumLearning.Control.Subsequence.Moments.tree`, `QuantumLearning.Control.Subsequence.Moments.observed`
- `LearnBridgeSeqNecessary.lean` · `QuantumLearning.Control.Subsequence.necessary`
- `LearnBridgeFeedbackCalibration.lean` · `QuantumLearning.Control.Feedback.necessary`
- `LearnBridgeAdaptiveNecessary.lean` · `QuantumLearning.Calibration.uniform_necessary`
- `LearnBridgeSeqMatrices.lean` · `QuantumLearning.Control.Cq.Subsequence.Half.uniform`
- `LearnBridgeSeqMatrixLimit.lean` · `QuantumLearning.Control.Cq.Subsequence.Half.additive`, `QuantumLearning.Control.Cq.Subsequence.Half.limit`
- `LearnBridgeSeqComplete.lean` · `QuantumLearning.Control.Cq.Subsequence.Half.total`, `QuantumLearning.Control.Cq.Subsequence.Half.convergence`
- `LearnBridgeSeqIntegrated.lean` · `QuantumLearning.Control.Cq.Subsequence.Half.integrated`
- `LearnBridgeSeqControl.lean` · `QuantumLearning.Control.Subsequence.fixed_policies`
- `LearnBridgeWeakTensor.lean` · `QuantumLearning.Calibration.Subsequence.Stable.tensor`
- `LearnBridgeWeakKernels.lean` · `QuantumLearning.Stationary.Subsequence.extract`
- `LearnBridgeWeakProducts.lean` · `QuantumLearning.Stationary.Subsequence.Kernels.products`
- `LearnBridgeWeakScore.lean` · `QuantumLearning.Stationary.Subsequence.Kernels.score`
- `LearnBridgeWeakExposure.lean` · `QuantumLearning.Stationary.Subsequence.Kernels.recorded`
- `LearnBridgeWeakQuantum.lean` · `QuantumLearning.Stationary.Subsequence.Kernels.actual`
- `LearnBridgeWeakSession.lean` · `QuantumLearning.Stationary.Subsequence.fixed_policies`
- `LearnBridgeWeakEscape.lean` · `QuantumLearning.Stationary.Subsequence.escape`

### D272 · What can a single exposed spin measure?

**Lean** · Lines 4861–4883

One-spin controls, cancellation by sign averaging and the error of the rectangular integral.

- `LearnBridgeIsolation.lean` · `QuantumLearning.Control.Spin.isolate_generator`, `QuantumLearning.Control.Spin.isolate_channel`
- `LearnBridgePulseBoxComplex.lean` · `QuantumLearning.Control.Spin.Rectangle.expand`, `QuantumLearning.Control.Spin.Rectangle.combine`
- `LearnBridgePulseBoxEstimate.lean` · `QuantumLearning.Control.Spin.Rectangle.filtered`, `QuantumLearning.Control.Spin.Rectangle.rectangle`

### D273 · How much can a product measurement miss?

**Lean** · Lines 4885–4900 · S46

Product test bound and its sharp exponent, proved in the next four passages.

- `LearnBridgeOperatorProduct.lean` · `QuantumLearning.ProductTest.product`
- `LearnBridgeProductSharp.lean` · `QuantumLearning.ProductTest.Sharp.sharp`
- `PaperWitnessProducts.lean` · `QuantumLearning.PaperWitness.Products.bounded`, `QuantumLearning.PaperWitness.Products.sharp`
- `PaperAuditJensenRate.lean` · `QuantumLearning.ProductTest.Averaging.tighter_product`, `QuantumLearning.ProductTest.Averaging.price_formula`

### D274 · Proof following How much can a product measurement miss?

**Lean** · Lines 4902–4917

Finite compression and the two-variable inequality. The Lean proof supplies the required inequality directly.

- `LearnBridgeDiscretization.lean` · `QuantumLearning.ProductTest.coefficient_approx`
- `LearnBridgeLp.lean` · `QuantumLearning.ProductTest.difference_limit`
- `LearnBridgeSignLaw.lean` · `QuantumLearning.ProductTest.paired_sign_test`
- `LearnBridgeAmbient.lean` · `QuantumLearning.ProductTest.bilinear`
- `LearnBridgePeel.lean` · `QuantumLearning.ProductTest.Tested.bilinear`
- `PaperAuditFHarmonics.lean` · `QuantumLearning.ProductTest.Harmonics.bilinear_two`, `QuantumLearning.ProductTest.Harmonics.product_two`

### D275 · Choosing the first measurement

**Lean** · Lines 4919–4936

Clipped covariance, entrywise powers, Gaussian test and both moment inequalities.

- `LearnBridgeFrame.lean` · `QuantumLearning.ProductTest.spectrum`, `QuantumLearning.ProductTest.Spectrum.scale_bound`
- `LearnBridgeClip.lean` · `QuantumLearning.ProductTest.clip_bounds`, `QuantumLearning.ProductTest.Spectrum.clipped_lower`
- `LearnBridgeGaussianSigns.lean` · `QuantumLearning.ProductTest.sign_cov`
- `LearnBridgeSchurPower.lean` · `QuantumLearning.ProductTest.vector_le`, `QuantumLearning.ProductTest.powers`
- `LearnBridgeSinhPower.lean` · `QuantumLearning.ProductTest.sinh_bounds`, `QuantumLearning.ProductTest.rounded_square`, `QuantumLearning.ProductTest.rounded_bounds`
- `LearnBridgeEnsemble.lean` · `QuantumLearning.ProductTest.random_endpoint`

### D276 · Induction

**Lean** · Lines 4938–4949

Jensen’s inequality applied to the endpoint ensemble gives the stated recurrence. Keeping the factors gives the sharper constant in tighter_product, on general independent probability spaces. The earlier proof selects one endpoint.

- `LearnBridgeChoice.lean` · `QuantumLearning.ProductTest.pick_endpoint`
- `LearnBridgePeel.lean` · `QuantumLearning.ProductTest.Tested.peel`
- `LearnBridgeExponent.lean` · `QuantumLearning.ProductTest.induction_step`
- `LearnBridgeProduct.lean` · `QuantumLearning.ProductTest.finite_product_pow`
- `LearnBridgeOperatorProduct.lean` · `QuantumLearning.ProductTest.product`
- `PaperAuditJensen.lean` · `QuantumLearning.ProductTest.Averaging.fraction_bounds`, `QuantumLearning.ProductTest.Averaging.power_back`, `QuantumLearning.ProductTest.Averaging.homogeneous`, `QuantumLearning.ProductTest.Averaging.average`
- `PaperAuditJensenConstant.lean` · `QuantumLearning.ProductTest.Averaging.powered`, `QuantumLearning.ProductTest.Averaging.to_constant`
- `PaperAuditJensenEndpoints.lean` · `QuantumLearning.ProductTest.Averaging.ensemble`, `QuantumLearning.ProductTest.Averaging.at_zero_or_unit`
- `PaperAuditJensenInduction.lean` · `QuantumLearning.ProductTest.Averaging.cube_base`, `QuantumLearning.ProductTest.Averaging.price_step`, `QuantumLearning.ProductTest.Averaging.price_pos`, `QuantumLearning.ProductTest.Averaging.price_le`, `QuantumLearning.ProductTest.Averaging.by_averaging`
- `PaperAuditJensenProduct.lean` · `QuantumLearning.ProductTest.Averaging.coded`, `QuantumLearning.ProductTest.Averaging.independent_product`
- `PaperAuditJensenRate.lean` · `QuantumLearning.ProductTest.Averaging.twice`, `QuantumLearning.ProductTest.Averaging.price_formula`, `QuantumLearning.ProductTest.Averaging.factor_pow`, `QuantumLearning.ProductTest.Averaging.sharpened`, `QuantumLearning.ProductTest.Averaging.tighter_product`

### D277 · Sharpness

**Lean** · Lines 4951–4953

A finite table with small product norm relative to its square mean establishes sharpness.

- `LearnBridgeShiftProduct.lean` · `QuantumLearning.ProductTest.Sharp.score_bound`
- `LearnBridgeShiftWitness.lean` · `QuantumLearning.ProductTest.Sharp.table_one`, `QuantumLearning.ProductTest.Sharp.table_iota`
- `LearnBridgeProductSharp.lean` · `QuantumLearning.ProductTest.Sharp.sharp`

### D278 · Recovering all the time-ordered moments

**Lean** · Lines 4955–4969

Separate cells, collision bounds and recovery of each ordered moment on the operational quotient.

- `LearnBridgeMomentRate.lean` · `QuantumLearning.Control.moment_rate`, `QuantumLearning.Control.moment_zero`
- `LearnBridgeOperationalRate.lean` · `QuantumLearning.Control.inverse`, `QuantumLearning.Control.inverse_zero`
- `LearnBridgeFiniteInverse.lean` · `QuantumLearning.Control.Spin.finite_inverse`, `QuantumLearning.Control.Spin.finite_zero`

### D279 · Averaging in time and choosing a finite experiment

**Lean** · Lines 4971–4973

Cell averages, approximation on compact families, and both implications of the temporal mesh criterion.

- `LearnBridgeCellAverage.lean` · `QuantumLearning.Control.Bath.averaged`
- `LearnBridgeAverageStability.lean` · `QuantumLearning.Control.average_uniform_pair`
- `LearnBridgeAverageLimit.lean` · `QuantumLearning.Control.all_averages`, `QuantumLearning.Control.dyadic_moment`
- `LearnBridgeMeshCompact.lean` · `QuantumLearning.Control.mesh_equivalences`
- `LearnBridgeMeshEquivalence.lean` · `QuantumLearning.Control.continuous_control`

### D280 · Dependence on the microscopic representative

**Lean** · Lines 4975–4986

A two-level counterexample at a fixed coarse mesh, decay of the representative dependence and closure of the equivalences.

- `LearnBridgeDarkIdentity.lean` · `QuantumLearning.Control.Counterexample.same_gap`, `QuantumLearning.Control.Counterexample.same_control`, `QuantumLearning.Control.Counterexample.same_spin`
- `LearnBridgeDarkCubic.lean` · `QuantumLearning.Control.Counterexample.first_two`, `QuantumLearning.Control.Counterexample.third`
- `LearnBridgeAveragingFailure.lean` · `QuantumLearning.Control.Counterexample.third_gap`, `QuantumLearning.Control.Counterexample.spin_separates`, `QuantumLearning.Control.Counterexample.changes_distance`
- `LearnBridgeCoherenceCubic.lean` · `QuantumLearning.Control.Counterexample.cubic_identity`, `QuantumLearning.Control.Counterexample.short_exposure`
- `LearnBridgeCubicSign.lean` · `QuantumLearning.Control.Counterexample.imaginary_strict`
- `LearnBridgeRepresentativeRate.lean` · `QuantumLearning.Control.representative_rate`
- `LearnBridgeDysonRepresentative.lean` · `QuantumLearning.Control.dyson_representative`
- `LearnBridgeMetricCriterion.lean` · `QuantumLearning.Control.Spin.Actual.Represents.criterion`

### D281 · Proofs for stationary Gaussian environments

**Guide** · Lines 4988–4988

Appendix heading.

### D282 · Testing an ordered covariance by bounded functions

**Lean** · Lines 4990–5010

Ordered Fourier estimate, time reversal and interval restriction.

- `LearnBridgeOrderedDual.lean` · `QuantumLearning.Stationary.Dual.ordered`
- `LearnBridgeWindowDual.lean` · `QuantumLearning.Stationary.Dual.Window.ordered_four`
- `LearnBridgeWindowOperational.lean` · `QuantumLearning.Stationary.Dual.Window.four`

### D283 · From one contraction to all interventions

**Lean** · Lines 5012–5030

Ordered contractions in the forward and backward series, through interventions and final observation.

- `LearnBridgeWickFour.lean` · `QuantumLearning.Stationary.Wick.Receiver.four`
- `LearnBridgeWickMetric.lean` · `QuantumLearning.Stationary.Wick.metric_four`
- `LearnBridgeDysonWick.lean` · `QuantumLearning.Stationary.Wick.Receiver.dyson_series`
- `LearnBridgeFockResponse.lean` · `QuantumLearning.Stationary.Boson.vacuum_response`
- `LearnBridgeFockEquivalence.lean` · `QuantumLearning.Stationary.Boson.physical`
- `LearnBridgeCqGaussian.lean` · `QuantumLearning.Control.Cq.Field.distance_exact`

### D284 · Which stationary classes have finite covers?

**Lean** · Lines 5032–5046

Parseval on the doubled interval, finite covers, escape and its consequence for calibration.

- `LearnBridgeTaperParseval.lean` · `QuantumLearning.Stationary.taper_sum`
- `LearnBridgeModeExpansion.lean` · `QuantumLearning.Stationary.Spectrum.expansion`
- `LearnBridgeSpectralSquare.lean` · `QuantumLearning.Stationary.Spectrum.Close.rectangle`
- `LearnBridgeEscapeModes.lean` · `QuantumLearning.Stationary.escape_of_covered`, `QuantumLearning.Stationary.covered_of_escape`
- `LearnBridgeStationaryEscape.lean` · `QuantumLearning.Stationary.Wick.Readout.Tuning.adaptive_iff`
- `LearnBridgeEscapeCalibration.lean` · `QuantumLearning.Stationary.Wick.escape_class`
- `LearnBridgeFeedbackEscape.lean` · `QuantumLearning.Stationary.Wick.During.escape_class`
- `LearnBridgeLabEscape.lean` · `QuantumLearning.Stationary.Lab.metric_escape`
- `LearnBridgeSpreadLimit.lean` · `QuantumLearning.Stationary.Examples.operational_limit`
- `LearnBridgeWeakKernels.lean` · `QuantumLearning.Stationary.Subsequence.extract`, `QuantumLearning.Stationary.Subsequence.Kernels.ordered`
- `LearnBridgeWeakProducts.lean` · `QuantumLearning.Stationary.Subsequence.Kernels.products`, `QuantumLearning.Stationary.Subsequence.Kernels.average`
- `LearnBridgeWeakExposure.lean` · `QuantumLearning.Stationary.Subsequence.Kernels.exposure`, `QuantumLearning.Stationary.Subsequence.Kernels.recorded`
- `LearnBridgeWeakSession.lean` · `QuantumLearning.Stationary.Subsequence.fixed_policies`
- `LearnBridgeWeakEscape.lean` · `QuantumLearning.Stationary.Subsequence.escape`

### D285 · Odd and even outputs of a four-level probe

**Lean** · Lines 5048–5074

Four probe levels recover the real and imaginary components at a frequency.

- `LearnBridgeDiagonalExponent.lean` · `QuantumLearning.Stationary.Wick.Receiver.exponent_diag`
- `LearnBridgePilot.lean` · `QuantumLearning.Stationary.Wick.Readout.Budget.pilot_law`
- `LearnBridgeFourLevels.lean` · `QuantumLearning.Stationary.Wick.Readout.Budget.four_formula`
- `LearnBridgeParitySettings.lean` · `QuantumLearning.Stationary.Wick.Readout.Budget.reconstruct`
- `LearnBridgeRealModulation.lean` · `QuantumLearning.Stationary.Spectrum.coefficient_parts`
- `LearnBridgeTuning.lean` · `QuantumLearning.Stationary.Wick.Readout.Tuning.dot_eq`

### D286 · Error of the ratio

**Lean** · Lines 5076–5088

Stable ratio on the accepted disk, including the cost of rejecting an estimate.

- `LearnBridgeSmallSignal.lean` · `QuantumLearning.Stationary.Wick.Path.estimate`
- `LearnBridgeContrastStable.lean` · `QuantumLearning.Stationary.Wick.Inverse.Small.stable`
- `LearnBridgeParityMoments.lean` · `QuantumLearning.Stationary.Wick.Readout.Tuning.weighted_four`
- `LearnBridgeModeMoments.lean` · `QuantumLearning.Stationary.Wick.Readout.Tuning.moment4`

### D287 · Allocating preparations without a logarithmic loss

**Lean** · Lines 5090–5130

Pilot and reporting allocations, the sum of fourth moments and a joint probability bound.

- `LearnBridgeBandMass.lean` · `QuantumLearning.Stationary.Bands.Moment.group`
- `LearnBridgePilotCount.lean` · `QuantumLearning.Stationary.Samples.count_mean`
- `LearnBridgeCutCount.lean` · `QuantumLearning.Stationary.Samples.cutcount`
- `LearnBridgeBandCutoff.lean` · `QuantumLearning.Stationary.Bands.design_exists`
- `LearnBridgeGroupStatistics.lean` · `QuantumLearning.Stationary.Wick.Readout.Tuning.group_sum4`
- `LearnBridgeSurveyMeans.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.dyadic_loss`
- `LearnBridgeSurveyBudget.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.survey_cost`, `QuantumLearning.Stationary.Wick.Readout.Plan.survey_loss`
- `LearnBridgeSurveyReliability.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.reliable`

### D288 · Fitting a physical environment

**Lean** · Lines 5132–5133

Admissible fit on a finite grid and transfer to the operational distance.

- `LearnBridgeMeshAccuracy.lean` · `QuantumLearning.Stationary.Bands.Mesh.approximate`
- `LearnBridgeMeshFourth.lean` · `QuantumLearning.Stationary.Bands.Mesh.transfer`
- `LearnBridgeMeshPerformance.lean` · `QuantumLearning.Stationary.Bands.Mesh.predict`
- `LearnBridgeLabFit.lean` · `QuantumLearning.Stationary.Lab.Solves.accurate`
- `LearnBridgeIdealSurveyPrice.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.survey_rate`, `QuantumLearning.Stationary.Wick.Readout.Plan.minimax`
- `LearnBridgeGaussianRate.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.upper`

### D289 · The cost of finding an unknown line

**Lean** · Lines 5135–5144

Constant-field pair and separated unknown line experiments.

- `LearnBridgeLineSeparation.lean` · `QuantumLearning.Stationary.Lines.separation`, `QuantumLearning.Stationary.Lines.separation_same`, `QuantumLearning.Stationary.Lines.separation_distinct`
- `LearnBridgeLinePacking.lean` · `QuantumLearning.Stationary.Lines.packing_exists`, `QuantumLearning.Stationary.Lines.Packing.lines`, `QuantumLearning.Stationary.Lines.Packing.log_width`
- `LearnBridgeLineSearch.lean` · `QuantumLearning.Stationary.Lines.Fits.identify`
- `LearnBridgeArchiveTesting.lean` · `QuantumLearning.Stationary.Lines.Archive.Reports.compare`, `QuantumLearning.Stationary.Lines.Archive.Reports.weak`, `QuantumLearning.Stationary.Lines.Archive.Reports.known`
- `LearnBridgeOperationalPacking.lean` · `QuantumLearning.Stationary.Lines.Visible.price_le`
- `LearnBridgeDirectFinite.lean` · `QuantumLearning.Stationary.Info.Direct.ac`, `QuantumLearning.Stationary.Info.Direct.finite_kl`
- `LearnBridgeDirectTangent.lean` · `QuantumLearning.Stationary.Info.Direct.minorant`
- `LearnBridgeDirectPinsker.lean` · `QuantumLearning.Stationary.Info.Direct.pinsker`
- `LearnBridgeDirectDensity.lean` · `QuantumLearning.Stationary.Info.Direct.field_llr`
- `LearnBridgeDirectGaussian.lean` · `QuantumLearning.Stationary.Info.Direct.exact_kl`, `QuantumLearning.Stationary.Info.Direct.process_price`
- `LearnBridgeDirectProducts.lean` · `QuantumLearning.Stationary.Info.Direct.Paid.of_kl`, `QuantumLearning.Stationary.Info.Direct.Rate.batch`
- `LearnBridgeDirectDecision.lean` · `QuantumLearning.Stationary.Info.Direct.Bound.pinsker`, `QuantumLearning.Stationary.Info.Direct.Bound.branch`
- `LearnBridgeDirectChain.lean` · `QuantumLearning.Stationary.Info.Direct.Bound.mix`, `QuantumLearning.Stationary.Info.Direct.Bound.chain`
- `LearnBridgeDirectAdaptive.lean` · `QuantumLearning.Stationary.Info.Direct.Rate.adaptive`
- `LearnBridgeDirectPhysical.lean` · `QuantumLearning.Stationary.Info.Direct.scalar_map`, `QuantumLearning.Stationary.Info.Direct.factor`
- `LearnBridgeDirectSignal.lean` · `QuantumLearning.Stationary.Info.Direct.signal_rate`, `QuantumLearning.Stationary.Info.Direct.signal_test`
- `LearnBridgeDirectAtom.lean` · `QuantumLearning.Stationary.Info.Direct.dc_admissible`, `QuantumLearning.Stationary.Info.Direct.dc_atom`, `QuantumLearning.Stationary.Info.Direct.dc_sample`, `QuantumLearning.Stationary.Info.Direct.dc_law`, `QuantumLearning.Stationary.Info.Direct.dc_spectrum`, `QuantumLearning.Stationary.Info.Direct.dc_kernel`, `QuantumLearning.Stationary.Info.Direct.dc_projection`, `QuantumLearning.Stationary.Info.Direct.dc_energy`
- `LearnBridgeDirectProbe.lean` · `QuantumLearning.Stationary.Info.Direct.dc_controls`, `QuantumLearning.Stationary.Info.Direct.dc_shift`, `QuantumLearning.Stationary.Info.Direct.dc_shift_sq`, `QuantumLearning.Stationary.Info.Direct.dc_visibility`, `QuantumLearning.Stationary.Info.Direct.dc_probability`, `QuantumLearning.Stationary.Info.Direct.dc_derivative`, `QuantumLearning.Stationary.Info.Direct.dc_derivative_neg`
- `LearnBridgeDirectSeparation.lean` · `QuantumLearning.Stationary.Info.Direct.dcScale_pos`, `QuantumLearning.Stationary.Info.Direct.dc_contrast`, `QuantumLearning.Stationary.Info.Direct.dc_separation`, `QuantumLearning.Stationary.Info.Direct.dc_symmetric_separation`
- `LearnBridgeDirectEntropy.lean` · `QuantumLearning.Stationary.Info.Direct.dc_log_floor`, `QuantumLearning.Stationary.Info.Direct.dc_kl_floor`, `QuantumLearning.Stationary.Info.Direct.dc_charge_ceiling`, `QuantumLearning.Stationary.Info.Direct.dc_kl_ceiling`
- `LearnBridgeDirectWindow.lean` · `QuantumLearning.Stationary.Info.Direct.dc_window`, `QuantumLearning.Stationary.Info.Direct.dcCost_pos`, `QuantumLearning.Stationary.Info.Direct.DCWindow.ordered`, `QuantumLearning.Stationary.Info.Direct.DCWindow.low_pos`, `QuantumLearning.Stationary.Info.Direct.DCWindow.high_pos`, `QuantumLearning.Stationary.Info.Direct.DCWindow.values`, `QuantumLearning.Stationary.Info.Direct.DCWindow.low_ne`, `QuantumLearning.Stationary.Info.Direct.DCWindow.high_ne`, `QuantumLearning.Stationary.Info.Direct.DCWindow.low_allowed`, `QuantumLearning.Stationary.Info.Direct.DCWindow.high_allowed`, `QuantumLearning.Stationary.Info.Direct.DCWindow.charge_le`, `QuantumLearning.Stationary.Info.Direct.DCWindow.kl`
- `LearnBridgeDirectTesting.lean` · `QuantumLearning.Stationary.Info.Direct.dcSample_pos`, `QuantumLearning.Stationary.Info.Direct.DCWindow.separated`, `QuantumLearning.Stationary.Info.Direct.DCWindow.adaptive`, `QuantumLearning.Stationary.Info.Direct.DCWindow.testing`, `QuantumLearning.Stationary.Info.Direct.DCWindow.restricted`
- `LearnBridgeDirectCalibration.lean` · `QuantumLearning.Stationary.Info.Direct.DCWindow.ideal`, `QuantumLearning.Stationary.Info.Direct.DCWindow.noisy_bound`, `QuantumLearning.Stationary.Info.Direct.dc_rate`, `QuantumLearning.Stationary.Info.Direct.dc_lower_bound`
- `LearnBridgeDirectConstant.lean` · `QuantumLearning.Stationary.Info.Direct.dc_gaussian_phase`, `QuantumLearning.Stationary.Info.Direct.dc_identity`, `QuantumLearning.Stationary.Info.Direct.dc_constant`

### D290 · One trial

**Lean** · Lines 5146–5170

Frequency sum for a single purified trial, observation, and the adaptive lower bound.

- `LearnBridgeLineBessel.lean` · `QuantumLearning.Stationary.Lines.Setting.linear_bessel`
- `LearnBridgeLineEnergy.lean` · `QuantumLearning.Stationary.Lines.Setting.energy`
- `LearnBridgeLinePower.lean` · `QuantumLearning.Stationary.Lines.Setting.gaussian_bessel`
- `LearnBridgeLineMeasurement.lean` · `QuantumLearning.Stationary.Lines.Readout.contracted`
- `LearnBridgeLineTrial.lean` · `QuantumLearning.Stationary.Lines.simultaneous`
- `LearnBridgeArchiveRate.lean` · `QuantumLearning.Stationary.Lines.Archive.gaussian_lower`
- `LearnBridgeDetectorLower.lean` · `QuantumLearning.Stationary.Lines.Visible.gaussian_lower`
- `LearnBridgeIdealMinimax.lean` · `QuantumLearning.Stationary.Operational.ideal_minimax`

### D291 · The cost of a noisy bit with limited feedback

**Lean** · Lines 5172–5174

Reduction of a successful prediction to line identification.

- `LearnBridgeLineSearch.lean` · `QuantumLearning.Stationary.Lines.Fits.identify`
- `LearnBridgeLineRequirement.lean` · `QuantumLearning.Stationary.Lines.search`

### D292 · A sum rule for one record

**Lean** · Lines 5176–5197

Power, bias, forward and reverse information after detector errors.

- `LearnBridgeLinePairs.lean` · `QuantumLearning.Stationary.Lines.Setting.weighted`
- `LearnBridgeLineBias.lean` · `QuantumLearning.Stationary.Lines.Setting.total_bias`
- `LearnBridgeLineEffect.lean` · `QuantumLearning.Stationary.Lines.effect_gap`
- `LearnBridgeNoisyLine.lean` · `QuantumLearning.Stationary.Lines.gain_sq`
- `LearnBridgeNoisyEntropy.lean` · `QuantumLearning.Stationary.Lines.reverse`
- `LearnBridgeNoisyForward.lean` · `QuantumLearning.Stationary.Lines.forward`
- `LearnBridgeAdaptiveCharge.lean` · `QuantumLearning.Stationary.Info.Policy.adaptive`
- `LearnBridgeNoisySimulate.lean` · `QuantumLearning.Stationary.Operational.Noisy.simulate`

### D293 · How many batches can be saved?

**Lean** · Lines 5199–5227

Bound on the number of feedback rounds from a clipped likelihood process.

- `LearnBridgeLikelihoodBarrier.lean` · `QuantumLearning.Stationary.Info.Policy.crosses`
- `LearnBridgeBarrierInverse.lean` · `QuantumLearning.Stationary.Info.Policy.batch_lower`
- `LearnBridgeBatchedIdentification.lean` · `QuantumLearning.Stationary.Lines.identify`
- `LearnBridgeLineRequirement.lean` · `QuantumLearning.Stationary.Lines.dark_search`
- `LearnBridgeNoisyMinimax.lean` · `QuantumLearning.Stationary.Operational.noisy_minimax`
- `LearnBridgeBarrierLoss.lean` · `QuantumLearning.Stationary.Info.Crossing.negative_tail`, `QuantumLearning.Stationary.Info.Crossing.positive_mean`
- `LearnBridgeBarrierStopped.lean` · `QuantumLearning.Stationary.Info.Crossing.markov`, `QuantumLearning.Stationary.Info.Crossing.split`
- `LearnBridgeBarrierSteps.lean` · `QuantumLearning.Stationary.Info.Crossing.summable_cost`, `QuantumLearning.Stationary.Info.Crossing.credit_average`
- `LearnBridgeBarrierPrice.lean` · `QuantumLearning.Stationary.Info.Crossing.priced`, `QuantumLearning.Stationary.Info.Crossing.compare`
- `LearnBridgeBarrierIdentification.lean` · `QuantumLearning.Stationary.Info.Crossing.advance`, `QuantumLearning.Stationary.Info.Crossing.identification`
- `LearnBridgeBarrierRaise.lean` · `QuantumLearning.Stationary.Info.Crossing.factor_dominates`, `QuantumLearning.Stationary.Info.Crossing.correction_next`
- `LearnBridgeBarrierHit.lean` · `QuantumLearning.Stationary.Info.Crossing.crosses`
- `LearnBridgeBarrierLift.lean` · `QuantumLearning.Stationary.Info.Crossing.lifted`, `QuantumLearning.Stationary.Info.Crossing.raised_initial`
- `LearnBridgeBarrierBound.lean` · `QuantumLearning.Stationary.Info.Crossing.invert`, `QuantumLearning.Stationary.Info.Crossing.lower`

### D294 · The first spectral moment without feedback

**Lean** · Lines 5229–5264

Common trial, amplitude perturbations and the harmonic loss without feedback.

- `LearnBridgeLineDerivative.lean` · `QuantumLearning.Stationary.Lines.Setting.has_velocity`
- `LearnBridgeDerivativeSum.lean` · `QuantumLearning.Stationary.Lines.Setting.derivative_sum`
- `LearnBridgeLinePower.lean` · `QuantumLearning.Stationary.Lines.Setting.scaled_slope`
- `LearnBridgeLineTrial.lean` · `QuantumLearning.Stationary.Lines.simultaneous`
- `LearnBridgeOperationalPacking.lean` · `QuantumLearning.Stationary.Lines.Visible.harmonic_cost`
- `LearnBridgeNoisyFixed.lean` · `QuantumLearning.Stationary.Operational.any_fixed_depth`

### D295 · Recovering the field in the presence of errors

**Guide** · Lines 5266–5268

Introduction to the upper bound over the entire moment class.

### D296 · Choice of error norm

**Lean** · Lines 5270–5273

General exponent and choice of sequence norm.

- `LearnBridgeWindowDual.lean` · `QuantumLearning.Stationary.Dual.Window.ordered_real`
- `LearnBridgeWindowOperational.lean` · `QuantumLearning.Stationary.Dual.Window.real_exponent`
- `LearnBridgeDarkVariance.lean` · `QuantumLearning.Stationary.Dark.local_bound`

### D297 · Separating the contribution of distant frequencies

**Lean** · Lines 5275–5293

Low frequency expansion, leakage and the projection on a band.

- `LearnBridgeDarkLeakIntegral.lean` · `QuantumLearning.Stationary.Dark.Leak.coefficient_error`, `QuantumLearning.Stationary.Dark.Leak.stencil_bound`
- `LearnBridgeDarkLeakBand.lean` · `QuantumLearning.Stationary.Dark.Leak.band`
- `LearnBridgeProjGrid.lean` · `QuantumLearning.Stationary.Dark.Project.term_transfer`, `QuantumLearning.Stationary.Dark.Project.translate`
- `LearnBridgeProjResidual.lean` · `QuantumLearning.Stationary.Dark.Project.leak`
- `LearnBridgeProjDecay.lean` · `QuantumLearning.Stationary.Dark.Project.decay`

### D298 · The unobserved tail

**Lean** · Lines 5295–5302

Estimating the omitted tail from controlled frequencies.

- `LearnBridgeDarkLayout.lean` · `QuantumLearning.Stationary.Dark.cover_exists`
- `LearnBridgeDarkExtrapolate.lean` · `QuantumLearning.Stationary.Dark.Leak.shell_close`
- `LearnBridgeDarkTailPrice.lean` · `QuantumLearning.Stationary.Dark.price_tail`
- `LearnBridgeDarkFit.lean` · `QuantumLearning.Stationary.Dark.predict`
- `LearnBridgePlanInside.lean` · `QuantumLearning.Stationary.Dark.Plan.tail_nn`

### D299 · Allocation of accuracy

**Lean** · Lines 5304–5315

Dyadic sum of target errors with the chosen exponent.

- `LearnBridgeDarkSumThreshold.lean` · `QuantumLearning.Stationary.Dark.threshold_sum`
- `LearnBridgeProjThreshold.lean` · `QuantumLearning.Stationary.Dark.Project.threshold`

### D300 · Estimators for screening and for reporting

**Lean** · Lines 5317–5339

Bias, moment and concentration bounds for the raw estimates.

- `LearnBridgeRawBernstein.lean` · `QuantumLearning.Stationary.Dark.bernstein`
- `LearnBridgeDarkRaw.lean` · `QuantumLearning.Stationary.Dark.raw_moment`
- `LearnBridgeBiasMoments.lean` · `QuantumLearning.Stationary.Dark.Original.raw_estimator`
- `LearnBridgeBiasEuclidean.lean` · `QuantumLearning.Stationary.Dark.Original.original_bias`, `QuantumLearning.Stationary.Dark.Original.original_moment`

### D301 · A common estimate within a band

**Lean** · Lines 5341–5358

Error in projecting independent estimates, within and across the bands.

- `LearnBridgeProjIndependent.lean` · `QuantumLearning.Stationary.Dark.Project.independent_real`
- `LearnBridgeProjEstimator.lean` · `QuantumLearning.Stationary.Dark.Project.expansion`
- `LearnBridgeProjTotal.lean` · `QuantumLearning.Stationary.Dark.Project.risk_band`, `QuantumLearning.Stationary.Dark.Project.risk_total`

### D302 · An independent estimate if a frequency survives

**Lean** · Lines 5360–5376

Independent estimate at selected frequencies and the additional cost in one round.

- `LearnBridgeReportPilot.lean` · `QuantumLearning.Stationary.Dark.Reporting.response_inverse`
- `LearnBridgeReportGuarantee.lean` · `QuantumLearning.Stationary.Dark.Reporting.guarantee`
- `LearnBridgeReportCombined.lean` · `QuantumLearning.Stationary.Dark.Reporting.total_correction`

### D303 · What to measure again

**Lean** · Lines 5378–5424

Schedule of screens, false retention and rejection probabilities, and final estimate.

- `LearnBridgeGateTrim.lean` · `QuantumLearning.Stationary.Dark.Gate.trim`
- `LearnBridgeGateSchedule.lean` · `QuantumLearning.Stationary.Dark.Gate.formula`
- `LearnBridgeGateSmall.lean` · `QuantumLearning.Stationary.Dark.Gate.small`
- `LearnBridgeGateStrong.lean` · `QuantumLearning.Stationary.Dark.Gate.strong_scale`
- `LearnBridgeGateReject.lean` · `QuantumLearning.Stationary.Dark.Gate.miss`
- `LearnBridgeGateChoice.lean` · `QuantumLearning.Stationary.Dark.Gate.reporting`
- `LearnBridgeGateTotal.lean` · `QuantumLearning.Stationary.Dark.Gate.combined`

### D304 · Total estimation error

**Lean** · Lines 5426–5433

Total error after selection and projection.

- `LearnBridgeGateRisk.lean` · `QuantumLearning.Stationary.Dark.Gate.risk`
- `LearnBridgeGateTotal.lean` · `QuantumLearning.Stationary.Dark.Gate.combined`
- `LearnBridgeProjTotal.lean` · `QuantumLearning.Stationary.Dark.Project.risk_total`
- `LearnBridgePlanAll.lean` · `QuantumLearning.Stationary.Dark.Plan.Book.risk`
- `LearnBridgePlanGlobal.lean` · `QuantumLearning.Stationary.Dark.Plan.spectral_bound`

### D305 · Number of preparations

**Lean** · Lines 5435–5478

Expected preparation count, a deterministic cap, admissible fit and cost for the instrument model.

- `LearnBridgeGateCount.lean` · `QuantumLearning.Stationary.Dark.Gate.count`
- `LearnBridgeGateBill.lean` · `QuantumLearning.Stationary.Dark.Gate.principal`
- `LearnBridgeGateLeak.lean` · `QuantumLearning.Stationary.Dark.Gate.extra_total`
- `LearnBridgeGateStages.lean` · `QuantumLearning.Stationary.Dark.Gate.expense`
- `LearnBridgeBillTotal.lean` · `QuantumLearning.Stationary.Dark.Billing.all_charges`
- `LearnBridgePlanCap.lean` · `QuantumLearning.Stationary.Dark.Plan.Book.limit_event`
- `LearnBridgePlanMinimax.lean` · `QuantumLearning.Stationary.Dark.Plan.minimax`
- `LearnBridgeLabMinimax.lean` · `QuantumLearning.Stationary.Lab.noisy_minimax`, `QuantumLearning.Stationary.Lab.noisy_unrestricted`
- `LearnBridgeWireMinimax.lean` · `QuantumLearning.Stationary.Wire.classification`

### D306 · Source, receiver and encounter calculations

**Guide** · Lines 5480–5480

Guide to the astronomical models and the decision problems.

### D307 · Which part of the tide do I assign to the Earth?

**Model** · Lines 5482–5531

The fourth derivative splits into orbital and internal tides. Removing a body adds an explicit term from the recomputed forces. On all 401 supplied epochs Lean checks the nine printed table entries, three sensitivity ratios and the receiver input. The ephemeris, sky direction, gravitational transfer and satellite fits enter as physical or numerical inputs.

- `DustFieldDistance.lean` · `QuantumLearning.Receiver.Grain.Field.distance_laws`
- `DustFieldSum.lean` · `QuantumLearning.Receiver.Grain.Field.radiates`, `QuantumLearning.Receiver.Grain.Field.subtract`
- `DustFieldAgreement.lean` · `QuantumLearning.Receiver.Grain.Field.agreement`
- `DustFieldBalance.lean` · `QuantumLearning.Receiver.Grain.Field.projected_balance`
- `DustFieldPointwise.lean` · `QuantumLearning.Receiver.Grain.Field.two_calculations`
- `DustRetarded.lean` · `QuantumLearning.Receiver.Grain.Orbit.retarded_history`
- `DustFieldRelative.lean` · `QuantumLearning.Receiver.Grain.Field.pair_exchange`, `QuantumLearning.Receiver.Grain.Field.barycentre`, `QuantumLearning.Receiver.Grain.Field.internal_sum`, `QuantumLearning.Receiver.Grain.Field.jacobi`
- `DustFieldOpposition.lean` · `QuantumLearning.Receiver.Grain.Field.reverse_scalars`, `QuantumLearning.Receiver.Grain.Field.reverse_jerk`, `QuantumLearning.Receiver.Grain.Field.reverse_snap`, `QuantumLearning.Receiver.Grain.Field.cancel_pairs`
- `DustFieldCentre.lean` · `QuantumLearning.Receiver.Grain.Field.project_cancel`, `QuantumLearning.Receiver.Grain.Field.jerk_balance`, `QuantumLearning.Receiver.Grain.Field.snap_balance`
- `DustFieldRecentre.lean` · `QuantumLearning.Receiver.Grain.Field.internal_formula`, `QuantumLearning.Receiver.Grain.Field.centred_zero`, `QuantumLearning.Receiver.Grain.Field.remove_mixed`
- `DustFieldOrbitSplit.lean` · `QuantumLearning.Receiver.Grain.Field.total_mixed`, `QuantumLearning.Receiver.Grain.Field.inner_mixed`, `QuantumLearning.Receiver.Grain.Field.remove_fourth`, `QuantumLearning.Receiver.Grain.Field.resolve_system`
- `DustFieldOrigin.lean` · `QuantumLearning.Receiver.Grain.Field.project_sub`, `QuantumLearning.Receiver.Grain.Field.reframe`, `QuantumLearning.Receiver.Grain.Field.projected_source`, `QuantumLearning.Receiver.Grain.Field.shift_tide`
- `DustFieldResidual.lean` · `QuantumLearning.Receiver.Grain.Field.tidal_change`, `QuantumLearning.Receiver.Grain.Field.internal_self`, `QuantumLearning.Receiver.Grain.Field.changes_only`
- `DustFieldAttribution.lean` · `QuantumLearning.Receiver.Grain.Field.deleted_source`
- `DustFieldSample.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.power_physical`, `QuantumLearning.Receiver.Grain.Field.Samples.sum_power`, `QuantumLearning.Receiver.Grain.Field.Samples.rms_eq`, `QuantumLearning.Receiver.Grain.Field.Samples.same_lunar`
- `DustFieldGridA.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.countA`
- `DustFieldGridB.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.countB`
- `DustFieldGridC.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.countC`
- `DustFieldGridD.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.countD`
- `DustFieldEnergies.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.grid_size`, `QuantumLearning.Receiver.Grain.Field.Samples.template_columns`, `QuantumLearning.Receiver.Grain.Field.Samples.earth_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.orbit_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.orbitDelta_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.coarseDelta_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.forceDelta_energy`
- `DustFieldScale.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.rms_square`, `QuantumLearning.Receiver.Grain.Field.Samples.rms_bound`, `QuantumLearning.Receiver.Grain.Field.Samples.relative_bound`
- `DustFieldComparisons.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.earth_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.orbitDelta_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.coarseDelta_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.forceDelta_rms`
- `DustFieldSimpson.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.radius_limits`, `QuantumLearning.Receiver.Grain.Field.Samples.radius_sum`, `QuantumLearning.Receiver.Grain.Field.Samples.simpson_bounds`
- `DustFieldNorms.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.earth_radii`, `QuantumLearning.Receiver.Grain.Field.Samples.earth_limits`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_radii`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_limits`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_radii`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_limits`
- `DustFieldIntegrals.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.direct_simpson`, `QuantumLearning.Receiver.Grain.Field.Samples.earth_simpson`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_simpson`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_simpson`
- `DustFieldExcursion.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.interpolated_shear`, `QuantumLearning.Receiver.Grain.Field.Samples.travel_square`, `QuantumLearning.Receiver.Grain.Field.Samples.travel_bounds`
- `DustFieldGridMotion.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.same_exposure`, `QuantumLearning.Receiver.Grain.Field.Samples.earth_travel`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_panels`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_travel`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_panels`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_travel`
- `DustFieldReported.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.enclosed`, `QuantumLearning.Receiver.Grain.Field.Samples.satellite_table`, `QuantumLearning.Receiver.Grain.Field.Samples.source_variations`

### D308 · Has the tide already changed the separation?

**Guide** · Lines 5533–5535

Question about two free trajectories over the specified exposure.

### D309 · A comparison of histories

**Lean** · Lines 5537–5547 · S47

The solar phase and receiving date vary freely. The initial separation is a vector of one diameter in the plane perpendicular to propagation. The same free path defines endpoint contact.

- `DustSolar.lean` · `QuantumLearning.Receiver.Grain.live`
- `DustPast.lean` · `QuantumLearning.Receiver.Grain.solar_history`
- `DustRelease.lean` · `QuantumLearning.Receiver.Grain.Orbit.past_exposure`
- `DustEpoch.lean` · `QuantumLearning.Receiver.Grain.Orbit.all_times`, `QuantumLearning.Receiver.Grain.Orbit.final_size`
- `ReceiverSkyOneExposure.lean` · `QuantumLearning.Receiver.Decision.Sky.common_exposure`
- `ReceiverSkyCommonTrajectory.lean` · `QuantumLearning.Receiver.Decision.Sky.track_displacement`
- `PaperWitnessPhysicalExposure.lean` · `QuantumLearning.PaperWitness.Physical.paired_exposure`

### D310 · Proof following A comparison of histories

**Lean** · Lines 5549–5586

Retarded quadrupole, comparison with zero incident tide and displacement over an earlier interval.

- `DustQuadrupole.lean` · `QuantumLearning.Receiver.Grain.quadrupole`
- `DustOrbit.lean` · `QuantumLearning.Receiver.Grain.Orbit.radiates`
- `DustRetarded.lean` · `QuantumLearning.Receiver.Grain.Orbit.retarded_history`
- `DustHistory.lean` · `QuantumLearning.Receiver.Grain.earlier_motion`
- `DustIsolated.lean` · `QuantumLearning.Receiver.Grain.differs_in_every_interval`
- `DustImpulse.lean` · `QuantumLearning.Receiver.Grain.Orbit.motion_bounds`
- `DustRanges.lean` · `QuantumLearning.Receiver.Grain.Orbit.bound_error`
- `DustEpoch.lean` · `QuantumLearning.Receiver.Grain.Orbit.final_size`
- `DustPast.lean` · `QuantumLearning.Receiver.Grain.solar_history`

### D311 · An ephemeris example

**Lean** · Lines 5588–5593 · S48

Displacement under the interpolated integer table for every initial direction. The 401 samples are fixed inputs.

- `DustDisplacement.lean` · `QuantumLearning.Receiver.Grain.earth_motion`, `QuantumLearning.Receiver.Grain.concrete_motion`
- `DustDistance.lean` · `QuantumLearning.Receiver.Grain.distance_changes`
- `PaperWitnessPhysicalExposure.lean` · `QuantumLearning.PaperWitness.Physical.paired_tabulation`

### D312 · Proof following An ephemeris example

**Lean** · Lines 5595–5609

Weighted integration and error of the solution of the initial value problem. Directional distance changes also yield a contact threshold.

- `DustQuadrature.lean` · `QuantumLearning.Receiver.Grain.cubic_area`, `QuantumLearning.Receiver.Grain.basis_area`, `QuantumLearning.Receiver.Grain.weighted_panel`
- `DustMoment.lean` · `QuantumLearning.Receiver.Grain.seconds_integral`, `QuantumLearning.Receiver.Grain.earth_shear`, `QuantumLearning.Receiver.Grain.pair_squared`, `QuantumLearning.Receiver.Grain.earth_shear_squared`, `QuantumLearning.Receiver.Grain.shear_magnitude`, `QuantumLearning.Receiver.Grain.exact_numerator`
- `DustVolterra.lean` · `QuantumLearning.Receiver.Grain.evolve_bound`, `QuantumLearning.Receiver.Grain.evolve_sub`, `QuantumLearning.Receiver.Grain.evolve_distance`, `QuantumLearning.Receiver.Grain.evolve_constant`, `QuantumLearning.Receiver.Grain.evolve_congr`
- `DustUnique.lean` · `QuantumLearning.Receiver.Grain.path_continuous`, `QuantumLearning.Receiver.Grain.motion_eq`, `QuantumLearning.Receiver.Grain.Small.fixed`, `QuantumLearning.Receiver.Grain.velocity_eq`, `QuantumLearning.Receiver.Grain.Small.unique`
- `DustError.lean` · `QuantumLearning.Receiver.Grain.Small.separation_bound`, `QuantumLearning.Receiver.Grain.Small.first_error`, `QuantumLearning.Receiver.Grain.Small.displacement_error`
- `DustDisplacement.lean` · `QuantumLearning.Receiver.Grain.truncation`, `QuantumLearning.Receiver.Grain.final_positions`, `QuantumLearning.Receiver.Grain.concrete_motion`
- `DustDistance.lean` · `QuantumLearning.Receiver.Grain.change_metres`
- `DustContact.lean` · `QuantumLearning.Receiver.Grain.encounter`
- `DustFieldEnergies.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.grid_size`, `QuantumLearning.Receiver.Grain.Field.Samples.template_columns`, `QuantumLearning.Receiver.Grain.Field.Samples.earth_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.orbit_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.orbitDelta_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.coarseDelta_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.forceDelta_energy`
- `DustFieldGridMotion.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.same_exposure`, `QuantumLearning.Receiver.Grain.Field.Samples.earth_travel`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_panels`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_travel`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_panels`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_travel`
- `ReceiverDecisionSampling.lean` · `QuantumLearning.Receiver.Decision.Confined.panel_point`, `QuantumLearning.Receiver.Decision.Confined.stored_coord`, `QuantumLearning.Receiver.Decision.Confined.three_values`, `QuantumLearning.Receiver.Decision.Confined.in_exposure`, `QuantumLearning.Receiver.Decision.Confined.sampled_value`
- `ReceiverDecisionSingleField.lean` · `QuantumLearning.Receiver.Decision.Confined.exact_advantages`, `QuantumLearning.Receiver.Decision.Confined.stored_displacement`, `QuantumLearning.Receiver.Decision.Confined.stored_encounter`, `QuantumLearning.Receiver.Decision.Confined.same_input`

### D313 · One schedule for different decisions

**Lean** · Lines 5611–5615

Role of a common background and a common pair of output laws.

- `ReceiverDecisionAverage.lean` · `QuantumLearning.Receiver.Decision.average_in`, `QuantumLearning.Receiver.Decision.shift`
- `ReceiverDecisionCommon.lean` · `QuantumLearning.Receiver.Decision.common_background`

### D314 · Proof of Theorem \refth:waveform

**Lean** · Lines 5617–5665

The growth of the record space, intermediate measurements and conditional controls obey the same bound. The physical pair of energies generates the qubit rotations. Lean checks the 600 pulses, their total duration, their field values and a single schedule for every closed convex criterion.

- `ReceiverDecisionSequence.lean` · `QuantumLearning.Receiver.Decision.run_bound`
- `ReceiverDecisionInstrument.lean` · `QuantumLearning.Receiver.Decision.experiment_condition`
- `ReceiverDecisionCommon.lean` · `QuantumLearning.Receiver.Decision.common_background`
- `ReceiverDecisionDual.lean` · `QuantumLearning.Receiver.Decision.quotient_distance`
- `ReceiverDecisionTrain.lean` · `QuantumLearning.Receiver.Decision.realization`
- `ReceiverDecisionUniversal.lean` · `QuantumLearning.Receiver.Decision.one_qubit`
- `ReceiverDecisionTide.lean` · `QuantumLearning.Receiver.Decision.tidal_experiment`
- `ReceiverDecisionOptimal.lean` · `QuantumLearning.Receiver.Decision.success_bound`, `QuantumLearning.Receiver.Decision.probability`
- `ReceiverDecisionSpectrum.lean` · `QuantumLearning.Receiver.Decision.Confined.tide_entries`, `QuantumLearning.Receiver.Decision.Confined.twice`, `QuantumLearning.Receiver.Decision.Confined.axes`, `QuantumLearning.Receiver.Decision.Confined.spectrum`
- `ReceiverDecisionInteraction.lean` · `QuantumLearning.Receiver.Decision.Confined.interaction`, `QuantumLearning.Receiver.Decision.Confined.turn_energy`, `QuantumLearning.Receiver.Decision.Confined.difference`, `QuantumLearning.Receiver.Decision.Confined.energy_limit`, `QuantumLearning.Receiver.Decision.Confined.aligned`, `QuantumLearning.Receiver.Decision.Confined.maximum_energy`
- `ReceiverDecisionMean.lean` · `QuantumLearning.Receiver.Decision.Confined.mean_is_insufficient`, `QuantumLearning.Receiver.Decision.Confined.particle_mass`
- `ReceiverDecisionConfiguration.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.scalar_bound`, `QuantumLearning.Receiver.Decision.Confined.Geometry.multiplier_mem`, `QuantumLearning.Receiver.Decision.Confined.Geometry.act_apply`
- `ReceiverDecisionMultiply.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.symmetric`, `QuantumLearning.Receiver.Decision.Confined.Geometry.bounded`
- `ReceiverDecisionOperator.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.signal_bound`, `QuantumLearning.Receiver.Decision.Confined.Geometry.op_bound`, `QuantumLearning.Receiver.Decision.Confined.Geometry.frequency_bound`
- `ReceiverDecisionDriven.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.generator_symmetric`, `QuantumLearning.Receiver.Decision.Confined.Geometry.generator_rate`, `QuantumLearning.Receiver.Decision.Confined.Geometry.pulse_cost`
- `ReceiverDecisionChanging.lean` · `QuantumLearning.Receiver.Decision.Confined.Motion.separation`
- `ReceiverDecisionRecording.lean` · `QuantumLearning.Receiver.Decision.Confined.stack_norm`, `QuantumLearning.Receiver.Decision.Confined.kraus_total`, `QuantumLearning.Receiver.Decision.Confined.coherent_record`
- `ReceiverDecisionBranches.lean` · `QuantumLearning.Receiver.Decision.Confined.control_symmetric`, `QuantumLearning.Receiver.Decision.Confined.branch_bound`
- `ReceiverDecisionEnlarge.lean` · `QuantumLearning.Receiver.Decision.Confined.history_bound`, `QuantumLearning.Receiver.Decision.Confined.original_run`
- `ReceiverDecisionKeep.lean` · `QuantumLearning.Receiver.Decision.Confined.History.record`, `QuantumLearning.Receiver.Decision.Confined.History.feedback`, `QuantumLearning.Receiver.Decision.Confined.History.measure`, `QuantumLearning.Receiver.Decision.Confined.records_condition`
- `ReceiverDecisionAdaptive.lean` · `QuantumLearning.Receiver.Decision.Confined.records_iff`, `QuantumLearning.Receiver.Decision.Confined.adaptive_schedule`
- `ReceiverDecisionBasis.lean` · `QuantumLearning.Receiver.Decision.Confined.real_half`, `QuantumLearning.Receiver.Decision.Confined.twice_half`, `QuantumLearning.Receiver.Decision.Confined.decode_encode`, `QuantumLearning.Receiver.Decision.Confined.encode_decode`, `QuantumLearning.Receiver.Decision.Confined.change_inner`, `QuantumLearning.Receiver.Decision.Confined.balanced`
- `ReceiverDecisionLabels.lean` · `QuantumLearning.Receiver.Decision.Confined.physical_scale`, `QuantumLearning.Receiver.Decision.Confined.diagonal`, `QuantumLearning.Receiver.Decision.Confined.label_change`, `QuantumLearning.Receiver.Decision.Confined.label_solution`
- `ReceiverDecisionLabelPulse.lean` · `QuantumLearning.Receiver.Decision.Confined.label_symmetric`, `QuantumLearning.Receiver.Decision.Confined.label_distance`, `QuantumLearning.Receiver.Decision.Confined.one_label`
- `ReceiverDecisionLabelTrain.lean` · `QuantumLearning.Receiver.Decision.Confined.project_scale`, `QuantumLearning.Receiver.Decision.Confined.pulse_phase`, `QuantumLearning.Receiver.Decision.Confined.labelled_train`, `QuantumLearning.Receiver.Decision.Confined.physical_train`
- `ReceiverDecisionActual.lean` · `QuantumLearning.Receiver.Decision.Confined.pulse_count`, `QuantumLearning.Receiver.Decision.Confined.seconds_pos`, `QuantumLearning.Receiver.Decision.Confined.duration`, `QuantumLearning.Receiver.Decision.Confined.physical_coefficient`, `QuantumLearning.Receiver.Decision.Confined.scale_pos`, `QuantumLearning.Receiver.Decision.Confined.incident`
- `ReceiverDecisionSchedule.lean` · `QuantumLearning.Receiver.Decision.Confined.schedule_phase`, `QuantumLearning.Receiver.Decision.Confined.signal_only`, `QuantumLearning.Receiver.Decision.Confined.admissible_train`, `QuantumLearning.Receiver.Decision.Confined.observe_law`, `QuantumLearning.Receiver.Decision.Confined.scheduled_decisions`
- `ReceiverDecisionSampling.lean` · `QuantumLearning.Receiver.Decision.Confined.panel_point`, `QuantumLearning.Receiver.Decision.Confined.stored_coord`, `QuantumLearning.Receiver.Decision.Confined.three_values`, `QuantumLearning.Receiver.Decision.Confined.in_exposure`, `QuantumLearning.Receiver.Decision.Confined.sampled_value`
- `ReceiverDecisionProgrammed.lean` · `QuantumLearning.Receiver.Decision.Confined.recover_field`, `QuantumLearning.Receiver.Decision.Confined.programme_earth`, `QuantumLearning.Receiver.Decision.Confined.scaled_background`, `QuantumLearning.Receiver.Decision.Confined.offset_exact`, `QuantumLearning.Receiver.Decision.Confined.csv_to_receiver`
- `ReceiverDecisionAdvantages.lean` · `QuantumLearning.Receiver.Decision.Confined.baseline_mem`, `QuantumLearning.Receiver.Decision.Confined.shifted_wave`, `QuantumLearning.Receiver.Decision.Confined.known_ceiling`, `QuantumLearning.Receiver.Decision.Confined.either_ceiling`, `QuantumLearning.Receiver.Decision.Confined.admissible_readout`, `QuantumLearning.Receiver.Decision.Confined.achieved`

### D315 · Units and numerical bounds

**Lean** · Lines 5667–5672

SI conversion and bounds on the sine and the gain at orthogonality.

- `ReceiverDecisionSI.lean` · `QuantumLearning.Receiver.Decision.scale_formula`, `QuantumLearning.Receiver.Decision.unit_bounds`
- `ReceiverDecisionPhysical.lean` · `QuantumLearning.Receiver.Decision.earth_angles`
- `ReceiverDecisionOdds.lean` · `QuantumLearning.Receiver.Decision.fitted_excess`
- `ReceiverDecisionGain.lean` · `QuantumLearning.Receiver.Decision.perfect_gain`
- `ReceiverDecisionThreshold.lean` · `QuantumLearning.Receiver.Decision.fitted_threshold`
- `ReceiverDecisionMean.lean` · `QuantumLearning.Receiver.Decision.Confined.mean_is_insufficient`, `QuantumLearning.Receiver.Decision.Confined.particle_mass`
- `ReceiverDecisionActual.lean` · `QuantumLearning.Receiver.Decision.Confined.pulse_count`, `QuantumLearning.Receiver.Decision.Confined.seconds_pos`, `QuantumLearning.Receiver.Decision.Confined.duration`, `QuantumLearning.Receiver.Decision.Confined.physical_coefficient`, `QuantumLearning.Receiver.Decision.Confined.scale_pos`, `QuantumLearning.Receiver.Decision.Confined.incident`
- `ReceiverDecisionSchedule.lean` · `QuantumLearning.Receiver.Decision.Confined.schedule_phase`, `QuantumLearning.Receiver.Decision.Confined.signal_only`, `QuantumLearning.Receiver.Decision.Confined.admissible_train`, `QuantumLearning.Receiver.Decision.Confined.observe_law`, `QuantumLearning.Receiver.Decision.Confined.scheduled_decisions`

### D316 · Detection with a missing sign or phase

**Guide** · Lines 5674–5674

Introduction to missing signs and phases.

### D317 · Proof of Theorem \refth:signs

**Lean** · Lines 5676–5714

The second difference remains bounded under changes of register size and finite randomization. The same configuration schedule attains both optima by changing the readout.

- `ReceiverDecisionSignProtocol.lean` · `QuantumLearning.Receiver.Decision.affine_lines`
- `ReceiverDecisionSignDuhamel.lean` · `QuantumLearning.Receiver.Decision.second_bound`
- `ReceiverDecisionSignReceiver.lean` · `QuantumLearning.Receiver.Decision.prescribed`
- `ReceiverDecisionSignOptimal.lean` · `QuantumLearning.Receiver.Decision.both_signs`
- `ReceiverDecisionSignEarth.lean` · `QuantumLearning.Receiver.Decision.quadratic_excess`
- `ReceiverDecisionLinearHistory.lean` · `QuantumLearning.Receiver.Decision.Confined.unrestricted`, `QuantumLearning.Receiver.Decision.Confined.linear_cost`, `QuantumLearning.Receiver.Decision.Confined.cost_nonneg`, `QuantumLearning.Receiver.Decision.Confined.partial_record`, `QuantumLearning.Receiver.Decision.Confined.retained_affine`
- `ReceiverDecisionEvenHistory.lean` · `QuantumLearning.Receiver.Decision.Confined.two_paths`, `QuantumLearning.Receiver.Decision.Confined.one_piece`, `QuantumLearning.Receiver.Decision.Confined.all_pieces`
- `ReceiverDecisionKeptSigns.lean` · `QuantumLearning.Receiver.Decision.Confined.history_centered`, `QuantumLearning.Receiver.Decision.Confined.centered_of_adaptiveBinary`, `QuantumLearning.Receiver.Decision.Confined.include_fixed`
- `ReceiverDecisionKeptLottery.lean` · `QuantumLearning.Receiver.Decision.Confined.kept_centered`, `QuantumLearning.Receiver.Decision.Confined.include_lab`, `QuantumLearning.Receiver.Decision.Confined.kept_upper`, `QuantumLearning.Receiver.Decision.Confined.hidden_sign`
- `ReceiverDecisionAffineField.lean` · `QuantumLearning.Receiver.Decision.Confined.Geometry.mid_price`, `QuantumLearning.Receiver.Decision.Confined.Geometry.mid_observable`, `QuantumLearning.Receiver.Decision.Confined.Geometry.affine`
- `ReceiverDecisionSameSettings.lean` · `QuantumLearning.Receiver.Decision.Confined.one_schedule`, `QuantumLearning.Receiver.Decision.Confined.optimal_both`
- `ReceiverDecisionAdvantages.lean` · `QuantumLearning.Receiver.Decision.Confined.baseline_mem`, `QuantumLearning.Receiver.Decision.Confined.shifted_wave`, `QuantumLearning.Receiver.Decision.Confined.known_ceiling`, `QuantumLearning.Receiver.Decision.Confined.either_ceiling`, `QuantumLearning.Receiver.Decision.Confined.admissible_readout`, `QuantumLearning.Receiver.Decision.Confined.achieved`

### D318 · Proof of Proposition \refprop:circle

**Lean** · Lines 5716–5742

For the follow-up with a recorded setting, exact conditional probabilities and the exact two-component dust history identify the same field. The signed readout attains (4.00012–4.00050) × 10⁻⁶⁸ per exposure for twice the orbital phase. A point samples one direction. No fraction of the information of a larger system follows from local data alone.

- `ReceiverDecisionCircleMoments.lean` · `QuantumLearning.Receiver.Decision.duration_total`, `QuantumLearning.Receiver.Decision.moment_one`, `QuantumLearning.Receiver.Decision.moment_three`, `QuantumLearning.Receiver.Decision.sine_moment`, `QuantumLearning.Receiver.Decision.sine_range`
- `ReceiverDecisionCircleWave.lean` · `QuantumLearning.Receiver.Decision.midpoint_angles`, `QuantumLearning.Receiver.Decision.physical_sampling`, `QuantumLearning.Receiver.Decision.every_phase`, `QuantumLearning.Receiver.Decision.antipodal`
- `ReceiverDecisionCircleProjection.lean` · `QuantumLearning.Receiver.Decision.twice_sine`, `QuantumLearning.Receiver.Decision.declination_cos`, `QuantumLearning.Receiver.Decision.node_loss`, `QuantumLearning.Receiver.Decision.negative_aspect`, `QuantumLearning.Receiver.Decision.axis_limits`
- `ReceiverDecisionCircleMixing.lean` · `QuantumLearning.Receiver.Decision.combined_law`, `QuantumLearning.Receiver.Decision.share_root`, `QuantumLearning.Receiver.Decision.combine_affinity`
- `ReceiverDecisionCircleConverse.lean` · `QuantumLearning.Receiver.Decision.ceiling_circle`
- `ReceiverDecisionCircleMinimax.lean` · `QuantumLearning.Receiver.Decision.circle_minimax`, `QuantumLearning.Receiver.Decision.all_dates`
- `ReceiverDecisionCircleHistory.lean` · `QuantumLearning.Receiver.Decision.same_radiation`
- `ReceiverDecisionKeptCircle.lean` · `QuantumLearning.Receiver.Decision.Confined.no_phase_choice`, `QuantumLearning.Receiver.Decision.Confined.circle_at_date`
- `ReceiverSkyReadout.lean` · `QuantumLearning.Receiver.Decision.Sky.balanced_mass`, `QuantumLearning.Receiver.Decision.Sky.signed_prob`, `QuantumLearning.Receiver.Decision.Sky.physical_pair`
- `ReceiverSkyDecode.lean` · `QuantumLearning.Receiver.Decision.Sky.action_positive`, `QuantumLearning.Receiver.Decision.Sky.axis_small`, `QuantumLearning.Receiver.Decision.Sky.undo_mass`, `QuantumLearning.Receiver.Decision.Sky.recover`, `QuantumLearning.Receiver.Decision.Sky.tagged_physical`
- `ReceiverSkyChord.lean` · `QuantumLearning.Receiver.Decision.Sky.qubit_chord`, `QuantumLearning.Receiver.Decision.Sky.any_reading`, `QuantumLearning.Receiver.Decision.Sky.roots_balanced`, `QuantumLearning.Receiver.Decision.Sky.isometry`
- `ReceiverSkyTags.lean` · `QuantumLearning.Receiver.Decision.Sky.tag_law`, `QuantumLearning.Receiver.Decision.Sky.weighted_roots`, `QuantumLearning.Receiver.Decision.Sky.tagged_roots`, `QuantumLearning.Receiver.Decision.Sky.observed_law`, `QuantumLearning.Receiver.Decision.Sky.observed_chord`, `QuantumLearning.Receiver.Decision.Sky.optimal_chord`
- `ReceiverSkyMetric.lean` · `QuantumLearning.Receiver.Decision.Sky.rotation_rate`, `QuantumLearning.Receiver.Decision.Sky.phase_rate`, `QuantumLearning.Receiver.Decision.Sky.record_rate`, `QuantumLearning.Receiver.Decision.Sky.instrument_bound`
- `ReceiverSkySize.lean` · `QuantumLearning.Receiver.Decision.Sky.factor_bounds`, `QuantumLearning.Receiver.Decision.Sky.phase_enclosure`, `QuantumLearning.Receiver.Decision.Sky.positive_info`, `QuantumLearning.Receiver.Decision.Sky.retained`
- `ReceiverSkySphere.lean` · `QuantumLearning.Receiver.Decision.Sky.angular_recovery`, `QuantumLearning.Receiver.Decision.Sky.all_directions`, `QuantumLearning.Receiver.Decision.Sky.full_measure`
- `ReceiverSkyTrajectory.lean` · `QuantumLearning.Receiver.Decision.Sky.wave_equal`, `QuantumLearning.Receiver.Decision.Sky.record_imp_wave`, `QuantumLearning.Receiver.Decision.Sky.path_imp_record`
- `ReceiverSkyDistinct.lean` · `QuantumLearning.Receiver.Decision.Sky.dark_symmetry`, `QuantumLearning.Receiver.Decision.Sky.signed_distinct`, `QuantumLearning.Receiver.Decision.Sky.record_eq_iff`, `QuantumLearning.Receiver.Decision.Sky.implement_signed`, `QuantumLearning.Receiver.Decision.Sky.readout_from_receiver`
- `ReceiverSkyEquivalence.lean` · `QuantumLearning.Receiver.Decision.Sky.equivalence`, `QuantumLearning.Receiver.Decision.Sky.one_experiment`
- `ReceiverSkyProduct.lean` · `QuantumLearning.Receiver.Decision.Sky.marginal`, `QuantumLearning.Receiver.Decision.Sky.joint_law`, `QuantumLearning.Receiver.Decision.Sky.root_formula`, `QuantumLearning.Receiver.Decision.Sky.joint_affinity`, `QuantumLearning.Receiver.Decision.Sky.product_distance`, `QuantumLearning.Receiver.Decision.Sky.small_roots`, `QuantumLearning.Receiver.Decision.Sky.product_rate`
- `ReceiverSkyPure.lean` · `QuantumLearning.Receiver.Decision.Sky.encoded_outcome`, `QuantumLearning.Receiver.Decision.Sky.encoded_unit`, `QuantumLearning.Receiver.Decision.Sky.encoded_chord`, `QuantumLearning.Receiver.Decision.Sky.all_instruments`, `QuantumLearning.Receiver.Decision.Sky.quantum_upper`
- `ReceiverSkyHidden.lean` · `QuantumLearning.Receiver.Decision.Sky.hidden_law`, `QuantumLearning.Receiver.Decision.Sky.extra_rate`, `QuantumLearning.Receiver.Decision.Sky.extended_law`, `QuantumLearning.Receiver.Decision.Sky.unchanged`, `QuantumLearning.Receiver.Decision.Sky.total_rate`, `QuantumLearning.Receiver.Decision.Sky.any_share`
- `ReceiverSkyReduction.lean` · `QuantumLearning.Receiver.Decision.Sky.unchanged_state`, `QuantumLearning.Receiver.Decision.Sky.attainable`, `QuantumLearning.Receiver.Decision.Sky.share_nonidentifiable`, `QuantumLearning.Receiver.Decision.Sky.no_positive_floor`
- `ReceiverSkyClassical.lean` · `QuantumLearning.Receiver.Decision.Sky.one_mass`, `QuantumLearning.Receiver.Decision.Sky.ordinary`
- `ReceiverSkyFisher.lean` · `QuantumLearning.Receiver.Decision.Sky.both_positive`, `QuantumLearning.Receiver.Decision.Sky.full_support`, `QuantumLearning.Receiver.Decision.Sky.ordinary_fisher`, `QuantumLearning.Receiver.Decision.Sky.finite_support`, `QuantumLearning.Receiver.Decision.Sky.finite_ambiguity`
- `ReceiverSkySolidAngle.lean` · `QuantumLearning.Receiver.Decision.Sky.point_and_pattern`, `QuantumLearning.Receiver.Decision.Sky.finite_points`
- `ReceiverSkyRotation.lean` · `QuantumLearning.Receiver.Decision.Sky.turn_solution`, `QuantumLearning.Receiver.Decision.Sky.turn_endpoint`, `QuantumLearning.Receiver.Decision.Sky.turn_determinant`, `QuantumLearning.Receiver.Decision.Sky.turn_counts`
- `ReceiverSkyCrossing.lean` · `QuantumLearning.Receiver.Decision.Sky.return_misses`, `QuantumLearning.Receiver.Decision.Sky.infall_hits`, `QuantumLearning.Receiver.Decision.Sky.crossing_record`, `QuantumLearning.Receiver.Decision.Sky.timed_record`
- `ReceiverSkyQuarter.lean` · `QuantumLearning.Receiver.Decision.Sky.orbit_reversal`, `QuantumLearning.Receiver.Decision.Sky.opposite_counts`
- `ReceiverSkyReversal.lean` · `QuantumLearning.Receiver.Decision.Sky.count_bounds`, `QuantumLearning.Receiver.Decision.Sky.same_total`
- `ReceiverSkyDifference.lean` · `QuantumLearning.Receiver.Decision.Sky.phase_unit`, `QuantumLearning.Receiver.Decision.Sky.gap_small`, `QuantumLearning.Receiver.Decision.Sky.cartesian`, `QuantumLearning.Receiver.Decision.Sky.relative_components`, `QuantumLearning.Receiver.Decision.Sky.gap_harmonic`, `QuantumLearning.Receiver.Decision.Sky.gap_wave`, `QuantumLearning.Receiver.Decision.Sky.gap_positive`
- `ReceiverSkyIncrement.lean` · `QuantumLearning.Receiver.Decision.Sky.vary_forcing`, `QuantumLearning.Receiver.Decision.Sky.evolve_increment`, `QuantumLearning.Receiver.Decision.Sky.trajectory_size`
- `ReceiverSkyLipschitz.lean` · `QuantumLearning.Receiver.Decision.Sky.displacement_gap`, `QuantumLearning.Receiver.Decision.Sky.displacement_residual`
- `ReceiverSkyStrict.lean` · `QuantumLearning.Receiver.Decision.Sky.shorter`, `QuantumLearning.Receiver.Decision.Sky.compress`
- `ReceiverSkyOpenSet.lean` · `QuantumLearning.Receiver.Decision.Sky.witness_open`, `QuantumLearning.Receiver.Decision.Sky.witness_nonempty`, `QuantumLearning.Receiver.Decision.Sky.witness_in`, `QuantumLearning.Receiver.Decision.Sky.positive_difference`
- `ReceiverSkyTransfer.lean` · `QuantumLearning.Receiver.Decision.Sky.transfer_bound`, `QuantumLearning.Receiver.Decision.Sky.strong_bound`
- `ReceiverSkyResidual.lean` · `QuantumLearning.Receiver.Decision.Sky.same_span`, `QuantumLearning.Receiver.Decision.Sky.same_size`, `QuantumLearning.Receiver.Decision.Sky.detailed_difference`, `QuantumLearning.Receiver.Decision.Sky.strong_axis`
- `ReceiverSkySeparate.lean` · `QuantumLearning.Receiver.Decision.Sky.endpoint_lower`, `QuantumLearning.Receiver.Decision.Sky.phase_moves_endpoint`, `QuantumLearning.Receiver.Decision.Sky.strict_contact`, `QuantumLearning.Receiver.Decision.Sky.labelled_difference`
- `ReceiverSkyIdentity.lean` · `QuantumLearning.Receiver.Decision.Sky.same_ceiling`, `QuantumLearning.Receiver.Decision.Sky.separate_fields`, `QuantumLearning.Receiver.Decision.Sky.endpoint_equivalent`, `QuantumLearning.Receiver.Decision.Sky.crossing_difference`, `QuantumLearning.Receiver.Decision.Sky.crossing_identifies`
- `ReceiverSkyExclusive.lean` · `QuantumLearning.Receiver.Decision.Sky.exclusive_ray`, `QuantumLearning.Receiver.Decision.Sky.exclusive_meas`, `QuantumLearning.Receiver.Decision.Sky.exclusive_inside`, `QuantumLearning.Receiver.Decision.Sky.exclusive_section`
- `ReceiverSkyTwin.lean` · `QuantumLearning.Receiver.Decision.Sky.rotate_ray`, `QuantumLearning.Receiver.Decision.Sky.turn_ray`, `QuantumLearning.Receiver.Decision.Sky.reciprocal_ray`, `QuantumLearning.Receiver.Decision.Sky.twin_error`
- `ReceiverSkyTwinIntegral.lean` · `QuantumLearning.Receiver.Decision.Sky.twin_cont`, `QuantumLearning.Receiver.Decision.Sky.twin_integral`
- `ReceiverSkySections.lean` · `QuantumLearning.Receiver.Decision.Sky.twin_section`, `QuantumLearning.Receiver.Decision.Sky.twin_area`, `QuantumLearning.Receiver.Decision.Sky.twin_probability`
- `ReceiverSkyEstimates.lean` · `QuantumLearning.Receiver.Decision.Sky.unique_bound`, `QuantumLearning.Receiver.Decision.Sky.twin_numbers`, `QuantumLearning.Receiver.Decision.Sky.numbers_at`, `QuantumLearning.Receiver.Decision.Sky.twin_same`
- `ReceiverSkyFraction.lean` · `QuantumLearning.Receiver.Decision.Sky.windowNumbers`, `QuantumLearning.Receiver.Decision.Sky.unique_range`, `QuantumLearning.Receiver.Decision.Sky.unique_symmetric`
- `ReceiverSkyReveal.lean` · `QuantumLearning.Receiver.Decision.Sky.erased_atoms`, `QuantumLearning.Receiver.Decision.Sky.valid_symbol`, `QuantumLearning.Receiver.Decision.Sky.erased_law`, `QuantumLearning.Receiver.Decision.Sky.blank`, `QuantumLearning.Receiver.Decision.Sky.unique_bit`
- `ReceiverSkyIntensity.lean` · `QuantumLearning.Receiver.Decision.Sky.erased_derivative`, `QuantumLearning.Receiver.Decision.Sky.erased_fisher`, `QuantumLearning.Receiver.Decision.Sky.relative_fisher`, `QuantumLearning.Receiver.Decision.Sky.mix_score`
- `ReceiverSkyReadBit.lean` · `QuantumLearning.Receiver.Decision.Sky.measured_values`, `QuantumLearning.Receiver.Decision.Sky.measured_slope`, `QuantumLearning.Receiver.Decision.Sky.bit_data_processing`
- `ReceiverSkyPointer.lean` · `QuantumLearning.Receiver.Decision.Sky.pointe_law`, `QuantumLearning.Receiver.Decision.Sky.read_law`, `QuantumLearning.Receiver.Decision.Sky.direct_read`, `QuantumLearning.Receiver.Decision.Sky.pointer_quantum_bound`, `QuantumLearning.Receiver.Decision.Sky.pointer_quantum_optimum`
- `ReceiverSkyShares.lean` · `QuantumLearning.Receiver.Decision.Sky.share_intervals`, `QuantumLearning.Receiver.Decision.Sky.measured_bit_fraction`, `QuantumLearning.Receiver.Decision.Sky.measured_q_fraction`, `QuantumLearning.Receiver.Decision.Sky.information_shares`
- `ReceiverSkyEvent.lean` · `QuantumLearning.Receiver.Decision.Sky.counts_same`, `QuantumLearning.Receiver.Decision.Sky.no_information`, `QuantumLearning.Receiver.Decision.Sky.no_count_bits`, `QuantumLearning.Receiver.Decision.Sky.same_overlap`, `QuantumLearning.Receiver.Decision.Sky.event_law`
- `ReceiverSkyIncoming.lean` · `QuantumLearning.Receiver.Decision.Sky.event_mass`, `QuantumLearning.Receiver.Decision.Sky.unique_mass`, `QuantumLearning.Receiver.Decision.Sky.orbit_record`, `QuantumLearning.Receiver.Decision.Sky.orbit_count`
- `ReceiverSkyBudget.lean` · `QuantumLearning.Receiver.Decision.Sky.symbol_yields`, `QuantumLearning.Receiver.Decision.Sky.orbit_shares`, `QuantumLearning.Receiver.Decision.Sky.orbit_percentages`
- `ReceiverSkyDirection.lean` · `QuantumLearning.Receiver.Decision.Sky.direction_meas`, `QuantumLearning.Receiver.Decision.Sky.direction_line`, `QuantumLearning.Receiver.Decision.Sky.direction_contains`, `QuantumLearning.Receiver.Decision.Sky.direction_avoids`, `QuantumLearning.Receiver.Decision.Sky.orbit_sets`, `QuantumLearning.Receiver.Decision.Sky.orbit_meas`
- `ReceiverSkyLaunch.lean` · `QuantumLearning.Receiver.Decision.Sky.partition_difference`, `QuantumLearning.Receiver.Decision.Sky.decision_split`, `QuantumLearning.Receiver.Decision.Sky.decision_ceiling`, `QuantumLearning.Receiver.Decision.Sky.decision_exact`
- `ReceiverSkyOrbitBit.lean` · `QuantumLearning.Receiver.Decision.Sky.orbit_direction`
- `ReceiverSkyReplay.lean` · `QuantumLearning.Receiver.Decision.Sky.reduced_replay`, `QuantumLearning.Receiver.Decision.Sky.blank_excludes`, `QuantumLearning.Receiver.Decision.Sky.replay_identity`
- `ReceiverSkyDecoder.lean` · `QuantumLearning.Receiver.Decision.Sky.decode_law`, `QuantumLearning.Receiver.Decision.Sky.nonzero_codewords`, `QuantumLearning.Receiver.Decision.Sky.separate_independent`, `QuantumLearning.Receiver.Decision.Sky.memory_floor`
- `ReceiverSkyRegister.lean` · `QuantumLearning.Receiver.Decision.Sky.orthogonal_law`, `QuantumLearning.Receiver.Decision.Sky.identity_register`, `QuantumLearning.Receiver.Decision.Sky.exact_register`, `QuantumLearning.Receiver.Decision.Sky.crossing_floor`
- `ReceiverSkyLabelLaw.lean` · `QuantumLearning.Receiver.Decision.Sky.conditional_law`, `QuantumLearning.Receiver.Decision.Sky.split_labels`
- `ReceiverSkyTagLaw.lean` · `QuantumLearning.Receiver.Decision.Sky.mark_fiber`, `QuantumLearning.Receiver.Decision.Sky.blank_fiber`, `QuantumLearning.Receiver.Decision.Sky.mark_meas`, `QuantumLearning.Receiver.Decision.Sky.overlap_blank`, `QuantumLearning.Receiver.Decision.Sky.mark_law`
- `ReceiverSkySufficient.lean` · `QuantumLearning.Receiver.Decision.Sky.area_weights`, `QuantumLearning.Receiver.Decision.Sky.common_mass`, `QuantumLearning.Receiver.Decision.Sky.rebuild_label`, `QuantumLearning.Receiver.Decision.Sky.recovery_law`, `QuantumLearning.Receiver.Decision.Sky.label_recovery`
- `ReceiverSkyLabels.lean` · `QuantumLearning.Receiver.Decision.Sky.record_distribution`, `QuantumLearning.Receiver.Decision.Sky.every_label_readout`
- `ReceiverSkyCrossingMemory.lean` · `QuantumLearning.Receiver.Decision.Sky.required_dimension`, `QuantumLearning.Receiver.Decision.Sky.incoming_statistics`
- `ReceiverSkyAverages.lean` · `QuantumLearning.Receiver.Decision.Sky.average_law`, `QuantumLearning.Receiver.Decision.Sky.average_zero`, `QuantumLearning.Receiver.Decision.Sky.average_witness`
- `ReceiverSkyRegionSplit.lean` · `QuantumLearning.Receiver.Decision.Sky.split_read`, `QuantumLearning.Receiver.Decision.Sky.part_good`, `QuantumLearning.Receiver.Decision.Sky.averaged_readout`
- `ReceiverSkyRepresentatives.lean` · `QuantumLearning.Receiver.Decision.Sky.position_representatives`, `QuantumLearning.Receiver.Decision.Sky.only_symbol`
- `ReceiverSkyPositionMemory.lean` · `QuantumLearning.Receiver.Decision.Sky.position_law`, `QuantumLearning.Receiver.Decision.Sky.full_position_memory`
- `ReceiverSkyContactTimes.lean` · `QuantumLearning.Receiver.Decision.Sky.along_plane`, `QuantumLearning.Receiver.Decision.Sky.continuous_track`, `QuantumLearning.Receiver.Decision.Sky.anyContact_compact`
- `ReceiverSkyContactGap.lean` · `QuantumLearning.Receiver.Decision.Sky.union_counts`, `QuantumLearning.Receiver.Decision.Sky.contact_gap`
- `ReceiverSkyCommonTrajectory.lean` · `QuantumLearning.Receiver.Decision.Sky.track_displacement`, `QuantumLearning.Receiver.Decision.Sky.endpoint_and_during`
- `ReceiverSkyOneExposure.lean` · `QuantumLearning.Receiver.Decision.Sky.common_exposure`

### D319 · Uncertainty in the shape of the signal

**Guide** · Lines 5744–5744

Introduction to the uncertain waveform.

### D320 · Proof of Theorem \refth:family

**Lean** · Lines 5746–5756

Support and distance of the signal set, converse and uniform test.

- `ReceiverDecisionFamilySupport.lean` · `QuantumLearning.Receiver.Decision.Family.support`
- `ReceiverDecisionFamilyDistance.lean` · `QuantumLearning.Receiver.Decision.Family.phase_family`
- `ReceiverDecisionFamilyNecessary.lean` · `QuantumLearning.Receiver.Decision.Family.calibrated_upper`, `QuantumLearning.Receiver.Decision.Family.uncalibrated_upper`
- `ReceiverDecisionFamilyReceiver.lean` · `QuantumLearning.Receiver.Decision.Family.robust`
- `ReceiverDecisionFamilyMinimax.lean` · `QuantumLearning.Receiver.Decision.Family.minimax`

### D321 · Which errors can erase the signal?

**Lean** · Lines 5758–5782

Pointwise errors, six background choices and the guaranteed detection for the fixed tube.

- `ReceiverDecisionCutoffTube.lean` · `QuantumLearning.Receiver.Decision.Drift.Cutoff.error`
- `ReceiverDecisionCutoffSeparation.lean` · `QuantumLearning.Receiver.Decision.Drift.Cutoff.separated`
- `ReceiverDecisionCutoffDetection.lean` · `QuantumLearning.Receiver.Decision.Drift.Cutoff.exact_test`
- `ReceiverDecisionCutoffSummary.lean` · `QuantumLearning.Receiver.Decision.Drift.Cutoff.boundaries`, `QuantumLearning.Receiver.Decision.Drift.Cutoff.fixed_error`

### D322 · Certifying a readout schedule

**Lean** · Lines 5784–5786

Partition choices and direct certificate of the optimum.

- `ReceiverAllCuts.lean` · `QuantumLearning.Receiver.all_boundaries`

### D323 · An upper bound

**Lean** · Lines 5788–5796

Dynamic program using one trial fit across all partitions, with outward bounds on intervals.

- `ReceiverSchedule.lean` · `QuantumLearning.Receiver.Report.upper_bound`, `QuantumLearning.Receiver.template_upper`
- `ReceiverBound.lean` · `QuantumLearning.Receiver.valid_bound`, `QuantumLearning.Receiver.split_panels`
- `ReceiverAllCuts.lean` · `QuantumLearning.Receiver.all_boundaries`
- `ReceiverLock.lean` · `QuantumLearning.Receiver.fixed_ceiling`

### D324 · A lower bound

**Lean** · Lines 5798–5811

Construction by rescaled signs and a common calibration constraint for a menu of designs.

- `ReceiverBranches.lean` · `QuantumLearning.Receiver.branch_info`
- `ReceiverCompose.lean` · `QuantumLearning.Receiver.LawControl.follow`
- `ReceiverPlan.lean` · `QuantumLearning.Receiver.calibrated_plan`
- `ReceiverRealize.lean` · `QuantumLearning.Receiver.realize_corrected`
- `ReceiverAdvantage.lean` · `QuantumLearning.Receiver.sharp_lower`
- `ReceiverFixed.lean` · `QuantumLearning.Receiver.Estimate.bound`

### D325 · Construction and checking

**Lean** · Lines 5813–5833

Bounds for all five rows and exclusion of the other fixed schedules. Optimization supplies candidate controls.

- `ReceiverTiming.lean` · `QuantumLearning.Receiver.Bracket.normalized_bounds`
- `ReceiverFive.lean` · `QuantumLearning.Receiver.five_bracket`
- `ReceiverSingle.lean` · `QuantumLearning.Receiver.single_bracket`
- `ReceiverEqual.lean` · `QuantumLearning.Receiver.equal_valid`, `QuantumLearning.Receiver.equal_bracket`
- `ReceiverLosslessTable.lean` · `QuantumLearning.Receiver.lossless_bracket`
- `ReceiverUniqueTiming.lean` · `QuantumLearning.Receiver.unique_fixed`
- `ReceiverDigits.lean` · `QuantumLearning.Receiver.compulsory_margin`

### D326 · Drifting backgrounds

**Lean** · Lines 5835–5844

Lossless merging, three grids, polynomial backgrounds and the remaining advantages.

- `ReceiverLossless.lean` · `QuantumLearning.Receiver.Lossless.upper`
- `ReceiverDecisionDriftTable.lean` · `QuantumLearning.Receiver.Decision.Drift.fine_intervals`, `QuantumLearning.Receiver.Decision.Drift.half_intervals`, `QuantumLearning.Receiver.Decision.Drift.coarse_intervals`
- `ReceiverDecisionDriftEarth.lean` · `QuantumLearning.Receiver.Decision.Drift.full_phase`
- `ReceiverDecisionDriftReadout.lean` · `QuantumLearning.Receiver.Decision.Drift.full_excess`, `QuantumLearning.Receiver.Decision.Drift.full_sign`

### D327 · A gain that survives a change of signal and lifetime

**Lean** · Lines 5846–5860 · S49

Gain under changes shared by the two receivers.

- `ReceiverLimitWorst.lean` · `QuantumLearning.Receiver.Robust.worst_range`, `QuantumLearning.Receiver.Robust.worst_gain`
- `ReceiverLimitPrecision.lean` · `QuantumLearning.Receiver.Robust.Test.relative_bound`, `QuantumLearning.Receiver.Robust.Test.realized`
- `PaperWitnessConstructions.lean` · `QuantumLearning.PaperWitness.Constructions.rotations`, `QuantumLearning.PaperWitness.Constructions.archive`, `QuantumLearning.PaperWitness.Constructions.sky`, `QuantumLearning.PaperWitness.Constructions.positive_design`, `QuantumLearning.PaperWitness.Constructions.both_errors`

### D328 · Proof following A gain that survives a change of signal and lifetime

**Lean** · Lines 5862–5887

Allow the single readout to refit and compare with reweighted signs.

- `ReceiverCoupledFree.lean` · `QuantumLearning.Receiver.Robust.free_best`
- `ReceiverCoupledPrice.lean` · `QuantumLearning.Receiver.Robust.block_price`
- `ReceiverCoupledCompare.lean` · `QuantumLearning.Receiver.Robust.Test.compare`
- `ReceiverCoupledRule.lean` · `QuantumLearning.Receiver.Robust.Test.guarantee`

### D329 · The shared error

**Lean** · Lines 5889–5899

Common pointwise perturbation and radial extremum.

- `ReceiverCoupledVector.lean` · `QuantumLearning.Receiver.Robust.projection_bound`, `QuantumLearning.Receiver.Robust.tangent`, `QuantumLearning.Receiver.Robust.distance_error`, `QuantumLearning.Receiver.Robust.loose_edge`
- `ReceiverCoupledTest.lean` · `QuantumLearning.Receiver.Robust.change_bound`

### D330 · The five inequalities

**Lean** · Lines 5901–5922

Rational enclosures for the five intervals at both error levels.

- `ReceiverCoupledEnclose.lean` · `QuantumLearning.Receiver.Robust.bounded_length`
- `ReceiverCoupledProof.lean` · `QuantumLearning.Receiver.Robust.all_rows`
- `ReceiverCoupledCertificate.lean` · `QuantumLearning.Receiver.Robust.certified`
- `ReceiverCoupledFine.lean` · `QuantumLearning.Receiver.Robust.fine_test`
- `ReceiverCoupledWide.lean` · `QuantumLearning.Receiver.Robust.wide_test`, `QuantumLearning.Receiver.Robust.shared_error`

### D331 · How close can I get to the guaranteed precision ratios?

**Lean** · Lines 5924–5950

Feasible controls approaching the lower guarantee and the direction of the comparison.

- `ReceiverLimitAttain.lean` · `QuantumLearning.Receiver.Robust.attainable`
- `ReceiverLimitPositive.lean` · `QuantumLearning.Receiver.Robust.positive_best`
- `ReceiverLimitPrecision.lean` · `QuantumLearning.Receiver.Robust.Test.realized`
- `ReceiverLimitWorst.lean` · `QuantumLearning.Receiver.Robust.example_allowed`, `QuantumLearning.Receiver.Robust.worst_gain`

### D332 · Do I need to redesign the receiver if I change the source calculation?

**Lean** · Lines 5952–5967

Changing the attribution of the source while keeping the receiver.

- `DustFieldPointwise.lean` · `QuantumLearning.Receiver.Grain.Field.two_calculations`
- `ReceiverJacobiActual.lean` · `QuantumLearning.Receiver.Robust.Jacobi.axis_value`, `QuantumLearning.Receiver.Robust.Jacobi.same_phase`, `QuantumLearning.Receiver.Robust.Jacobi.same_setting`, `QuantumLearning.Receiver.Robust.Jacobi.same_report`, `QuantumLearning.Receiver.Robust.Jacobi.report`
- `ReceiverJacobiBest.lean` · `QuantumLearning.Receiver.Robust.Jacobi.free_bracket`, `QuantumLearning.Receiver.Robust.Jacobi.last_bracket`, `QuantumLearning.Receiver.Robust.Jacobi.info_bounds`
- `ReceiverJacobiRedesign.lean` · `QuantumLearning.Receiver.Robust.Jacobi.retention`, `QuantumLearning.Receiver.Robust.Jacobi.improvement`, `QuantumLearning.Receiver.Robust.Jacobi.change_of_source`
- `DustFieldAttribution.lean` · `QuantumLearning.Receiver.Grain.Field.deleted_source`
- `DustFieldComparisons.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.earth_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.orbitDelta_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.coarseDelta_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.forceDelta_rms`
- `DustFieldReported.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.enclosed`, `QuantumLearning.Receiver.Grain.Field.Samples.satellite_table`, `QuantumLearning.Receiver.Grain.Field.Samples.source_variations`

### D333 · Changes of contact in a finite impact plane

**Lean** · Lines 5969–5984 · S50

Impact probability and strict focusing for the specified disk and regularity assumptions.

- `DustFocusLaw.lean` · `QuantumLearning.Receiver.Grain.Focus.probability_ratio`, `QuantumLearning.Receiver.Grain.Focus.focusing`, `QuantumLearning.Receiver.Grain.Focus.both_increase`
- `PaperWitnessFocusing.lean` · `QuantumLearning.PaperWitness.Focusing.duration`, `QuantumLearning.PaperWitness.Focusing.nonzero`, `QuantumLearning.PaperWitness.Focusing.traceless`, `QuantumLearning.PaperWitness.Focusing.initial`, `QuantumLearning.PaperWitness.Focusing.symmetric`, `QuantumLearning.PaperWitness.Focusing.regular`, `QuantumLearning.PaperWitness.Focusing.velocity`, `QuantumLearning.PaperWitness.Focusing.acceleration`, `QuantumLearning.PaperWitness.Focusing.isotropic`, `QuantumLearning.PaperWitness.Focusing.admissible`, `QuantumLearning.PaperWitness.Focusing.integrable`, `QuantumLearning.PaperWitness.Focusing.area`, `QuantumLearning.PaperWitness.Focusing.enclosed_diagonal`, `QuantumLearning.PaperWitness.Focusing.free_included`, `QuantumLearning.PaperWitness.Focusing.driven_included`, `QuantumLearning.PaperWitness.Focusing.baseline`, `QuantumLearning.PaperWitness.Focusing.geometric_mean`, `QuantumLearning.PaperWitness.Focusing.each_probability`

### D334 · Proof following Changes of contact in a finite impact plane

**Lean** · Lines 5986–5998

Symmetry, weighted integrated identity, strict term and sign reversal.

- `DustFocusWronskian.lean` · `QuantumLearning.Receiver.Grain.Focus.constant_w`, `QuantumLearning.Receiver.Grain.Focus.vanishes`, `QuantumLearning.Receiver.Grain.Focus.symmetric`
- `DustFocusPositive.lean` · `QuantumLearning.Receiver.Grain.Focus.positive_weight`
- `DustFocusBalance.lean` · `QuantumLearning.Receiver.Grain.Focus.trace_identity`, `QuantumLearning.Receiver.Grain.Focus.tr_diff`, `QuantumLearning.Receiver.Grain.Focus.tested_cont`, `QuantumLearning.Receiver.Grain.Focus.cost_cont`, `QuantumLearning.Receiver.Grain.Focus.balance_cont`, `QuantumLearning.Receiver.Grain.Focus.log_difference`
- `DustFocusOpposite.lean` · `QuantumLearning.Receiver.Grain.Focus.sign_gap`, `QuantumLearning.Receiver.Grain.Focus.each_sign`
- `DustFocusLaw.lean` · `QuantumLearning.Receiver.Grain.Focus.focusing`

### D335 · Which contacts does the tide add or remove?

**Lean** · Lines 6000–6048 · S51

Contact means membership at the end of the exposure. Counting all visits from release through the endpoint gives a different probability. The bound in contact_gap includes contacts present at release.

- `DustUniformEnergy.lean` · `QuantumLearning.Receiver.Grain.Uniform.Run.energy_lower`, `QuantumLearning.Receiver.Grain.Uniform.Run.energy_upper`
- `DustUniformProbability.lean` · `QuantumLearning.Receiver.Grain.Uniform.Run.change_in_fraction`
- `DustUniformCounts.lean` · `QuantumLearning.Receiver.Grain.Uniform.Run.first_arrival`, `QuantumLearning.Receiver.Grain.Uniform.Run.newly_cross`
- `DustUniformScale.lean` · `QuantumLearning.Receiver.Grain.Uniform.expansions`
- `DustExchange.lean` · `QuantumLearning.Receiver.Grain.impact_result`
- `PaperWitnessDust.lean` · `QuantumLearning.PaperWitness.Dust.reference_epoch`, `QuantumLearning.PaperWitness.Dust.shifted_epoch`
- `ReceiverSkyOneExposure.lean` · `QuantumLearning.Receiver.Decision.Sky.common_exposure`
- `ReceiverSkyCommonTrajectory.lean` · `QuantumLearning.Receiver.Decision.Sky.endpoint_and_during`
- `ReceiverSkyContactGap.lean` · `QuantumLearning.Receiver.Decision.Sky.contact_gap`
- `DustUniformConstant.lean` · `QuantumLearning.Receiver.Grain.Uniform.Run.constant_tide`

### D336 · Proof following Which contacts does the tide add or remove?

**Lean** · Lines 6050–6064

Uniform circular and tabulated results including contacts at positive times.

- `DustUniformWindow.lean` · `QuantumLearning.Receiver.Grain.Uniform.crossings`
- `DustUniformBand.lean` · `QuantumLearning.Receiver.Grain.Uniform.band_exchange`
- `DustUniformHistory.lean` · `QuantumLearning.Receiver.Grain.Uniform.epoch_contacts`
- `DustUniformRatio.lean` · `QuantumLearning.Receiver.Grain.Uniform.Run.net_error`
- `DustCounts.lean` · `QuantumLearning.Receiver.Grain.contacts`
- `DustExchange.lean` · `QuantumLearning.Receiver.Grain.change_intervals`, `QuantumLearning.Receiver.Grain.impact_result`
- `DustTally.lean` · `QuantumLearning.Receiver.Grain.exact_tally`
- `DustPolynomial.lean` · `QuantumLearning.Receiver.Grain.unit_monomial`, `QuantumLearning.Receiver.Grain.cubic_squared`, `QuantumLearning.Receiver.Grain.cost_formula`
- `DustCubic.lean` · `QuantumLearning.Receiver.Grain.cubic_rate`, `QuantumLearning.Receiver.Grain.accumulated_rate`, `QuantumLearning.Receiver.Grain.start`, `QuantumLearning.Receiver.Grain.end_point`
- `DustSeconds.lean` · `QuantumLearning.Receiver.Grain.panel_impulse`, `QuantumLearning.Receiver.Grain.physical_energy`, `QuantumLearning.Receiver.Grain.area_positive`, `QuantumLearning.Receiver.Grain.area_difference`

### D337 · Can contact change which material crosses the horizon?

**Lean** · Lines 6066–6086 · S52

A sufficient region of constants of motion for infall.

- `KerrFate.lean` · `QuantumLearning.Tidal.capture_margin`
- `KerrGeneralCapture.lean` · `QuantumLearning.Tidal.Flow.Infall.capture`, `QuantumLearning.Tidal.Flow.Infall.every_profile`
- `KerrInclination.lean` · `QuantumLearning.Tidal.Flow.Infall.inclination`
- `PaperWitnessKerr.lean` · `QuantumLearning.PaperWitness.Kerr.tilted_capture`

### D338 · Proof following Can contact change which material crosses the horizon?

**Lean** · Lines 6088–6111

Radial inequality, existence of the trajectory and proper time bound through the horizon.

- `KerrFate.lean` · `QuantumLearning.Tidal.speed_square`
- `KerrTransit.lean` · `QuantumLearning.Tidal.Flow.Infall.arrives`, `QuantumLearning.Tidal.Flow.Infall.inward`
- `KerrProperBound.lean` · `QuantumLearning.Tidal.Flow.Infall.on_time`, `QuantumLearning.Tidal.Flow.Infall.through`
- `KerrMinoDomain.lean` · `QuantumLearning.Tidal.Flow.Infall.common_chart`
- `KerrPolarClock.lean` · `QuantumLearning.Tidal.Flow.Infall.angular_proper`
- `KerrGeneralCapture.lean` · `QuantumLearning.Tidal.Flow.Infall.capture`
- `KerrInclination.lean` · `QuantumLearning.Tidal.Flow.Infall.inclination`

### D339 · Control with no interaction

**Lean** · Lines 6113–6119

Counterrotating incoming pair in the control case.

- `KerrTurning.lean` · `QuantumLearning.Tidal.Flow.exact_turns`
- `KerrBarrier.lean` · `QuantumLearning.Tidal.Flow.simple_turn`, `QuantumLearning.Tidal.Flow.no_infall`
- `KerrScattering.lean` · `QuantumLearning.Tidal.Flow.swing_equation`
- `KerrExperiment.lean` · `QuantumLearning.Tidal.Flow.control`

### D340 · Contact and breakup

**Lean** · Lines 6121–6143 · S53

Specified inelastic momentum transfer, daughter momenta and sufficient interval of speeds.

- `KerrInvariant.lean` · `QuantumLearning.Tidal.Flow.mass_identity`
- `KerrFragments.lean` · `QuantumLearning.Tidal.Flow.conserve`
- `KerrWindow.lean` · `QuantumLearning.Tidal.Flow.kick_iff`, `QuantumLearning.Tidal.Flow.daughter_permit`
- `KerrCapture.lean` · `QuantumLearning.Tidal.Flow.speed_interval`
- `KerrExperiment.lean` · `QuantumLearning.Tidal.Flow.two_outcomes`
- `PaperWitnessKerr.lean` · `QuantumLearning.PaperWitness.Kerr.split_outcomes`

### D341 · Proof following Contact and breakup

**Lean** · Lines 6145–6192

Construction of scattering and captured paths. The trajectories in the plot are a separate integration.

- `KerrScattering.lean` · `QuantumLearning.Tidal.Flow.clock_rate`, `QuantumLearning.Tidal.Flow.swing_equation`
- `KerrPlunge.lean` · `QuantumLearning.Tidal.Flow.radial_plunge`, `QuantumLearning.Tidal.Flow.angular_plunge`
- `KerrExperiment.lean` · `QuantumLearning.Tidal.Flow.solved`, `QuantumLearning.Tidal.Flow.plunges`, `QuantumLearning.Tidal.Flow.two_outcomes`
- `KerrCapture.lean` · `QuantumLearning.Tidal.Flow.captured_merged`, `QuantumLearning.Tidal.Flow.captured_daughter`
- `KerrReturnDays.lean` · `QuantumLearning.Tidal.Flow.Timing.enclose_return`, `QuantumLearning.Tidal.Flow.Timing.positive_return`, `QuantumLearning.Tidal.Flow.Timing.negative_return`, `QuantumLearning.Tidal.Flow.Timing.rounded_returns`
- `KerrInfallDays.lean` · `QuantumLearning.Tidal.Flow.Timing.start_root`, `QuantumLearning.Tidal.Flow.Timing.horizon_root`, `QuantumLearning.Tidal.Flow.Timing.lower_flight`, `QuantumLearning.Tidal.Flow.Timing.upper_flight`, `QuantumLearning.Tidal.Flow.Timing.plunge_days`
- `KerrFiveClocks.lean` · `QuantumLearning.Tidal.Flow.Timing.first_return`, `QuantumLearning.Tidal.Flow.Timing.first_crossing`, `QuantumLearning.Tidal.Flow.Timing.all_five_clocks`, `QuantumLearning.Tidal.Flow.Timing.reported_days`

### D342 · Integration check

**Computation** · Lines 6194–6195

The two controls first return after 54.522 and 54.523 days. The merger and both daughters first cross the horizon after 27.1073 days. Lean bounds the exact clocks to the displayed precision for all signed recoil speeds up to one millionth of the speed of light. It checks the two simulated turning radii against the analytic roots and compares the five stored times with the numerical reference. The geodesic solver supplies those records.

- `KerrExperiment.lean` · `QuantumLearning.Tidal.Flow.two_outcomes`
- `KerrReciprocalRoot.lean` · `QuantumLearning.Tidal.Flow.Timing.gap_identity`, `QuantumLearning.Tidal.Flow.Timing.amp_sq`, `QuantumLearning.Tidal.Flow.Timing.amp_below`, `QuantumLearning.Tidal.Flow.Timing.amp_above`, `QuantumLearning.Tidal.Flow.Timing.scatter_root`, `QuantumLearning.Tidal.Flow.Timing.infall_root`
- `KerrTimeBounds.lean` · `QuantumLearning.Tidal.Flow.Timing.day_pos`, `QuantumLearning.Tidal.Flow.Timing.sqrt_two`, `QuantumLearning.Tidal.Flow.Timing.elapsed`
- `KerrTurnRate.lean` · `QuantumLearning.Tidal.Flow.Timing.roots_sum`, `QuantumLearning.Tidal.Flow.Timing.inner_bounds`, `QuantumLearning.Tidal.Flow.Timing.ratio_bounds`, `QuantumLearning.Tidal.Flow.Timing.swing_weight`, `QuantumLearning.Tidal.Flow.Timing.comparison_form`, `QuantumLearning.Tidal.Flow.Timing.swing_bounds`
- `KerrTurnPrimitive.lean` · `QuantumLearning.Tidal.Flow.Timing.arc_deriv`, `QuantumLearning.Tidal.Flow.Timing.turn_pos`, `QuantumLearning.Tidal.Flow.Timing.antideriv_rate`, `QuantumLearning.Tidal.Flow.Timing.arc_bounds`
- `KerrTurnTime.lean` · `QuantumLearning.Tidal.Flow.Timing.extent_sq`, `QuantumLearning.Tidal.Flow.Timing.span_formula`, `QuantumLearning.Tidal.Flow.Timing.return_bounds`, `QuantumLearning.Tidal.Flow.Timing.span_mono`
- `KerrReturnDays.lean` · `QuantumLearning.Tidal.Flow.Timing.enclose_return`, `QuantumLearning.Tidal.Flow.Timing.positive_return`, `QuantumLearning.Tidal.Flow.Timing.negative_return`, `QuantumLearning.Tidal.Flow.Timing.rounded_returns`
- `KerrInfallData.lean` · `QuantumLearning.Tidal.Flow.Timing.binding_bounds`, `QuantumLearning.Tidal.Flow.Timing.merged_data`, `QuantumLearning.Tidal.Flow.Timing.fragment_data`
- `KerrInfallChart.lean` · `QuantumLearning.Tidal.Flow.Timing.exterior_radius`, `QuantumLearning.Tidal.Flow.Timing.chart_inclusion`, `QuantumLearning.Tidal.Flow.Timing.exterior_interval`, `QuantumLearning.Tidal.Flow.Timing.polar_limit`
- `KerrInfallPotential.lean` · `QuantumLearning.Tidal.Flow.Timing.potential_identity`, `QuantumLearning.Tidal.Flow.Timing.tail_bound`, `QuantumLearning.Tidal.Flow.Timing.linear_bound`
- `KerrInfallEnvelope.lean` · `QuantumLearning.Tidal.Flow.Timing.amp_nonneg`, `QuantumLearning.Tidal.Flow.Timing.split_amp`, `QuantumLearning.Tidal.Flow.Timing.tail_ratio`, `QuantumLearning.Tidal.Flow.Timing.amplified`
- `KerrInfallRate.lean` · `QuantumLearning.Tidal.Flow.Timing.root_identity`, `QuantumLearning.Tidal.Flow.Timing.infall_identity`, `QuantumLearning.Tidal.Flow.Timing.kernel_order`, `QuantumLearning.Tidal.Flow.Timing.infall_bounds`
- `KerrInfallPrimitive.lean` · `QuantumLearning.Tidal.Flow.Timing.prim_rate`, `QuantumLearning.Tidal.Flow.Timing.primitive_inward`, `QuantumLearning.Tidal.Flow.Timing.proper_interval`
- `KerrInfallDays.lean` · `QuantumLearning.Tidal.Flow.Timing.start_root`, `QuantumLearning.Tidal.Flow.Timing.horizon_root`, `QuantumLearning.Tidal.Flow.Timing.lower_flight`, `QuantumLearning.Tidal.Flow.Timing.upper_flight`, `QuantumLearning.Tidal.Flow.Timing.plunge_days`
- `KerrMetricRun.lean` · `QuantumLearning.Tidal.Flow.Timing.final_time_differences`, `QuantumLearning.Tidal.Flow.Timing.turn_brackets`, `QuantumLearning.Tidal.Flow.Timing.final_turn_differences`
- `KerrFiveClocks.lean` · `QuantumLearning.Tidal.Flow.Timing.first_return`, `QuantumLearning.Tidal.Flow.Timing.first_crossing`, `QuantumLearning.Tidal.Flow.Timing.all_five_clocks`, `QuantumLearning.Tidal.Flow.Timing.reported_days`

### D343 · Is the direction of the change in capture measurable?

**Lean** · Lines 6197–6224 · S54

Angular dependence of the capture fraction under a specified contact model.

- `DustDirectional.lean` · `QuantumLearning.Receiver.Grain.Population.law_permitted`
- `DustReversal.lean` · `QuantumLearning.Receiver.Grain.Population.smooth_opposite`
- `DustOrientation.lean` · `QuantumLearning.Receiver.Grain.Population.no_sign_rule`
- `PaperWitnessDust.lean` · `QuantumLearning.PaperWitness.Dust.matched_population`, `QuantumLearning.PaperWitness.Dust.calibrated_prediction`
- `DustThreshold.lean` · `QuantumLearning.Receiver.Grain.Population.positive_for_all`, `QuantumLearning.Receiver.Grain.Population.tolerance_digits`
- `KerrSpeed.lean` · `QuantumLearning.Tidal.Flow.speed_kms`

### D344 · Proof following Is the direction of the change in capture measurable?

**Lean** · Lines 6226–6235

For each radius, uniform sampling of directions gives identical distributions for the two laws. At one specified point east of the origin, their conditional mean benefits differ by one quarter of the permitted variation. An error smaller than half that gap suffices to recover the sign for this pair of laws.

- `DustDiskMoment.lean` · `QuantumLearning.Receiver.Grain.Population.ball_one`, `QuantumLearning.Receiver.Grain.Population.moment_disk`
- `DustIsotropic.lean` · `QuantumLearning.Receiver.Grain.Population.quarter_integral`, `QuantumLearning.Receiver.Grain.Population.wedge_sum`, `QuantumLearning.Receiver.Grain.Population.wedge_cont`, `QuantumLearning.Receiver.Grain.Population.wedge_moment`
- `DustDirectional.lean` · `QuantumLearning.Receiver.Grain.Population.directional_moment`
- `DustReversal.lean` · `QuantumLearning.Receiver.Grain.Population.quadratic_reversal`, `QuantumLearning.Receiver.Grain.Population.smooth_opposite`
- `DustOrientation.lean` · `QuantumLearning.Receiver.Grain.Population.baseline_match`, `QuantumLearning.Receiver.Grain.Population.identical_inputs`, `QuantumLearning.Receiver.Grain.Population.no_sign_rule`
- `ReceiverSkyRotation.lean` · `QuantumLearning.Receiver.Decision.Sky.turn_solution`, `QuantumLearning.Receiver.Decision.Sky.turn_endpoint`, `QuantumLearning.Receiver.Decision.Sky.turn_determinant`, `QuantumLearning.Receiver.Decision.Sky.turn_counts`
- `ReceiverSkyCrossing.lean` · `QuantumLearning.Receiver.Decision.Sky.return_misses`, `QuantumLearning.Receiver.Decision.Sky.infall_hits`, `QuantumLearning.Receiver.Decision.Sky.crossing_record`, `QuantumLearning.Receiver.Decision.Sky.timed_record`
- `ReceiverSkyQuarter.lean` · `QuantumLearning.Receiver.Decision.Sky.orbit_reversal`, `QuantumLearning.Receiver.Decision.Sky.opposite_counts`
- `ReceiverSkyReversal.lean` · `QuantumLearning.Receiver.Decision.Sky.count_bounds`, `QuantumLearning.Receiver.Decision.Sky.same_total`
- `ReceiverSkyDifference.lean` · `QuantumLearning.Receiver.Decision.Sky.phase_unit`, `QuantumLearning.Receiver.Decision.Sky.gap_small`, `QuantumLearning.Receiver.Decision.Sky.cartesian`, `QuantumLearning.Receiver.Decision.Sky.relative_components`, `QuantumLearning.Receiver.Decision.Sky.gap_harmonic`, `QuantumLearning.Receiver.Decision.Sky.gap_wave`, `QuantumLearning.Receiver.Decision.Sky.gap_positive`
- `ReceiverSkyIncrement.lean` · `QuantumLearning.Receiver.Decision.Sky.vary_forcing`, `QuantumLearning.Receiver.Decision.Sky.evolve_increment`, `QuantumLearning.Receiver.Decision.Sky.trajectory_size`
- `ReceiverSkyLipschitz.lean` · `QuantumLearning.Receiver.Decision.Sky.displacement_gap`, `QuantumLearning.Receiver.Decision.Sky.displacement_residual`
- `ReceiverSkyStrict.lean` · `QuantumLearning.Receiver.Decision.Sky.shorter`, `QuantumLearning.Receiver.Decision.Sky.compress`
- `ReceiverSkyOpenSet.lean` · `QuantumLearning.Receiver.Decision.Sky.witness_open`, `QuantumLearning.Receiver.Decision.Sky.witness_nonempty`, `QuantumLearning.Receiver.Decision.Sky.witness_in`, `QuantumLearning.Receiver.Decision.Sky.positive_difference`
- `ReceiverSkyTransfer.lean` · `QuantumLearning.Receiver.Decision.Sky.transfer_bound`, `QuantumLearning.Receiver.Decision.Sky.strong_bound`
- `ReceiverSkyResidual.lean` · `QuantumLearning.Receiver.Decision.Sky.same_span`, `QuantumLearning.Receiver.Decision.Sky.same_size`, `QuantumLearning.Receiver.Decision.Sky.detailed_difference`, `QuantumLearning.Receiver.Decision.Sky.strong_axis`
- `ReceiverSkySeparate.lean` · `QuantumLearning.Receiver.Decision.Sky.endpoint_lower`, `QuantumLearning.Receiver.Decision.Sky.phase_moves_endpoint`, `QuantumLearning.Receiver.Decision.Sky.strict_contact`, `QuantumLearning.Receiver.Decision.Sky.labelled_difference`
- `ReceiverSkyIdentity.lean` · `QuantumLearning.Receiver.Decision.Sky.same_ceiling`, `QuantumLearning.Receiver.Decision.Sky.separate_fields`, `QuantumLearning.Receiver.Decision.Sky.endpoint_equivalent`, `QuantumLearning.Receiver.Decision.Sky.crossing_difference`, `QuantumLearning.Receiver.Decision.Sky.crossing_identifies`
- `PaperAuditRings.lean` · `QuantumLearning.Receiver.Grain.Population.equal_on_radius`, `QuantumLearning.Receiver.Grain.Population.east_sample`, `QuantumLearning.Receiver.Grain.Population.sign_from_east`

### D345 · One measurement or five on the same template?

**Guide** · Lines 6237–6237

Introduction to the two placements of noise.

### D346 · A protected control and noisy sensors

**Lean** · Lines 6239–6260

Protected phase response, directional reduction and comparison using declared blocks.

- `GuardedPhaseSharp.lean` · `QuantumLearning.GuardedPhase.independent_uniform`, `QuantumLearning.GuardedPhase.uniform_one`, `QuantumLearning.GuardedPhase.uniform_identity`, `QuantumLearning.GuardedPhase.uniform_formula`, `QuantumLearning.GuardedPhase.finite_sharp`, `QuantumLearning.GuardedPhase.factor_limit`, `QuantumLearning.GuardedPhase.universal_sharp`
- `ReceiverDesign.lean` · `QuantumLearning.Receiver.matched_gain`
- `ReceiverFit.lean` · `QuantumLearning.Receiver.axis_support`
- `ReceiverCompose.lean` · `QuantumLearning.Receiver.LawControl.follow`
- `ReceiverCeiling.lean` · `QuantumLearning.Receiver.all_protected`
- `ReceiverProtectedOptimum.lean` · `QuantumLearning.Receiver.protected_attained`

### D347 · An explicit design without a search

**Lean** · Lines 6262–6274

Explicit settings, background cancellation and a strict advantage.

- `ReceiverDesign.lean` · `QuantumLearning.Receiver.strength_valid`, `QuantumLearning.Receiver.matched_gain`
- `ReceiverGain.lean` · `QuantumLearning.Receiver.protected_response`
- `ReceiverSeparation.lean` · `QuantumLearning.Receiver.device_calibrated`, `QuantumLearning.Receiver.strict_advantage`

### D348 · A certificate against every alternative timing

**Lean** · Lines 6276–6299

Bounds for the protected optimum, all alternatives and the gain in precision.

- `ReceiverProtectedTable.lean` · `QuantumLearning.Receiver.protected_endpoints`, `QuantumLearning.Receiver.internal_cut`
- `ReceiverFractionCheck.lean` · `QuantumLearning.Receiver.protected_gap_check`
- `ReceiverGains.lean` · `QuantumLearning.Receiver.protected_over_stored`
- `ReceiverDigits.lean` · `QuantumLearning.Receiver.protected_margin`

### D349 · Could randomizing the schedule improve either result?

**Lean** · Lines 6301–6312

Localization, strict gaps and the necessity of the schedule even with randomization.

- `ReceiverWalls.lean` · `QuantumLearning.Receiver.stored_minimizer`
- `ReceiverExclusion.lean` · `QuantumLearning.Receiver.window_exclusion`
- `ReceiverAveraging.lean` · `QuantumLearning.Receiver.strict_random_left`, `QuantumLearning.Receiver.strict_random_right`
- `ReceiverNecessity.lean` · `QuantumLearning.Receiver.only_five`
- `ReceiverFiveBest.lean` · `QuantumLearning.Receiver.fixed_matches_feedback`
- `ReceiverOnlyOne.lean` · `QuantumLearning.Receiver.only_one`
- `ReceiverOneBest.lean` · `QuantumLearning.Receiver.one_best_readout`

### D350 · When should I read a qubit?

**Lean** · Lines 6314–6329 · S55

The same unknown phase enters all three calls. Equal prior weights apply to the two arcs. Within each arc the phase is adversarial. The finite classical record may control every later preparation, measurement and final decision.

- `ReceiverSkyArcMinimax.lean` · `QuantumLearning.Receiver.Decision.Sky.shifted_arm`, `QuantumLearning.Receiver.Decision.Sky.combined_arm`, `QuantumLearning.Receiver.Decision.Sky.arc_three`, `QuantumLearning.Receiver.Decision.Sky.third_phase_optimum`
- `ReceiverSkySpinGuarantee.lean` · `QuantumLearning.Receiver.Decision.Sky.spin_guarantee`, `QuantumLearning.Receiver.Decision.Sky.spin_hamiltonian`, `QuantumLearning.Receiver.Decision.Sky.quarter_beyond_linear`
- `ReceiverSkyBranchSum.lean` · `QuantumLearning.Receiver.Decision.Sky.sum_of_shadows`, `QuantumLearning.Receiver.Decision.Sky.answer_shadow`, `QuantumLearning.Receiver.Decision.Sky.qubit_is_answer`, `QuantumLearning.Receiver.Decision.Sky.sharp_branch_bound`
- `ReceiverSkyWorstPair.lean` · `QuantumLearning.Receiver.Decision.Sky.adverse_pair`, `QuantumLearning.Receiver.Decision.Sky.adverse_readout_pair`
- `ReceiverSkyReadoutTree.lean` · `QuantumLearning.Receiver.Decision.Sky.extend_tree`, `QuantumLearning.Receiver.Decision.Sky.adaptive_readout_bound`, `QuantumLearning.Receiver.Decision.Sky.printed_error_percent`
- `ReceiverSkyErrorSaving.lean` · `QuantumLearning.Receiver.Decision.Sky.memory_saves`, `QuantumLearning.Receiver.Decision.Sky.measurable_saving`

### D351 · Proof following When should I read a qubit?

**Lean** · Lines 6331–6390

The degree bound uses a squared vector amplitude or a finite sum of branches. The extremal cubic has a one-qubit realization. The sum of squares bounds each leaf of a finite adaptive readout tree. A pair of endpoint phases witnesses the error bound.

- `ReceiverSkyOddCubic.lean` · `QuantumLearning.Receiver.Decision.Sky.crest_sq`, `QuantumLearning.Receiver.Decision.Sky.crest_range`, `QuantumLearning.Receiver.Decision.Sky.ripple_is_cubic`, `QuantumLearning.Receiver.Decision.Sky.ripple_top`, `QuantumLearning.Receiver.Decision.Sky.ripple_sign`, `QuantumLearning.Receiver.Decision.Sky.ripple_factor`, `QuantumLearning.Receiver.Decision.Sky.ripple_edge`, `QuantumLearning.Receiver.Decision.Sky.ripple_lower`, `QuantumLearning.Receiver.Decision.Sky.best_cubic`
- `ReceiverSkyThirdContrast.lean` · `QuantumLearning.Receiver.Decision.Sky.third_contrast`
- `ReceiverSkyFolded.lean` · `QuantumLearning.Receiver.Decision.Sky.real_third`, `QuantumLearning.Receiver.Decision.Sky.pair_real`, `QuantumLearning.Receiver.Decision.Sky.powers3_shadow`
- `ReceiverSkyPhaseArcs.lean` · `QuantumLearning.Receiver.Decision.Sky.unit_shadow`, `QuantumLearning.Receiver.Decision.Sky.folded_upper`, `QuantumLearning.Receiver.Decision.Sky.folded_lower`, `QuantumLearning.Receiver.Decision.Sky.arc_upper`
- `ReceiverSkyThreeQueries.lean` · `QuantumLearning.Receiver.Decision.Sky.query_shadow`, `QuantumLearning.Receiver.Decision.Sky.three_query_bound`
- `ReceiverSkyQubitMixer.lean` · `QuantumLearning.Receiver.Decision.Sky.mix_action`, `QuantumLearning.Receiver.Decision.Sky.mix_norm`, `QuantumLearning.Receiver.Decision.Sky.shift_action`, `QuantumLearning.Receiver.Decision.Sky.shift_norm`, `QuantumLearning.Receiver.Decision.Sky.shift_twice`, `QuantumLearning.Receiver.Decision.Sky.split_sq`, `QuantumLearning.Receiver.Decision.Sky.pm_norm`, `QuantumLearning.Receiver.Decision.Sky.sum_output`, `QuantumLearning.Receiver.Decision.Sky.output_cross`
- `ReceiverSkyCubicGate.lean` · `QuantumLearning.Receiver.Decision.Sky.two_windows_norm`, `QuantumLearning.Receiver.Decision.Sky.two_windows_cross`, `QuantumLearning.Receiver.Decision.Sky.two_windows_response`
- `ReceiverSkyArcRecipe.lean` · `QuantumLearning.Receiver.Decision.Sky.prepare_angle`, `QuantumLearning.Receiver.Decision.Sky.arc_bounded`, `QuantumLearning.Receiver.Decision.Sky.arc_response`, `QuantumLearning.Receiver.Decision.Sky.arcs_attained`
- `ReceiverSkyArcMinimax.lean` · `QuantumLearning.Receiver.Decision.Sky.shifted_arm`, `QuantumLearning.Receiver.Decision.Sky.combined_arm`, `QuantumLearning.Receiver.Decision.Sky.arc_three`, `QuantumLearning.Receiver.Decision.Sky.third_phase_optimum`
- `ReceiverSkyArcNumbers.lean` · `QuantumLearning.Receiver.Decision.Sky.corrected_value`, `QuantumLearning.Receiver.Decision.Sky.quarter_cos`, `QuantumLearning.Receiver.Decision.Sky.quarter_peak`, `QuantumLearning.Receiver.Decision.Sky.quarter_probabilities`
- `ReceiverSkySpinEvolution.lean` · `QuantumLearning.Receiver.Decision.Sky.tone_add`, `QuantumLearning.Receiver.Decision.Sky.tone_unit`, `QuantumLearning.Receiver.Decision.Sky.tone_zero`, `QuantumLearning.Receiver.Decision.Sky.tone_real`, `QuantumLearning.Receiver.Decision.Sky.branch_action`, `QuantumLearning.Receiver.Decision.Sky.branch_symm`, `QuantumLearning.Receiver.Decision.Sky.branch_distance`, `QuantumLearning.Receiver.Decision.Sky.tone_derivative`, `QuantumLearning.Receiver.Decision.Sky.branch_derivative`
- `ReceiverSkyBranchSegment.lean` · `QuantumLearning.Receiver.Decision.Sky.branches_zero`, `QuantumLearning.Receiver.Decision.Sky.branches_global`, `QuantumLearning.Receiver.Decision.Sky.charge_branch`, `QuantumLearning.Receiver.Decision.Sky.spin_phase`, `QuantumLearning.Receiver.Decision.Sky.spin_output`
- `ReceiverSkySpinRun.lean` · `QuantumLearning.Receiver.Decision.Sky.spin_run`, `QuantumLearning.Receiver.Decision.Sky.spin_law`
- `ReceiverSkyTuned.lean` · `QuantumLearning.Receiver.Decision.Sky.edge_range`, `QuantumLearning.Receiver.Decision.Sky.arc_control`
- `ReceiverSkySpinGuarantee.lean` · `QuantumLearning.Receiver.Decision.Sky.spin_guarantee`, `QuantumLearning.Receiver.Decision.Sky.spin_hamiltonian`, `QuantumLearning.Receiver.Decision.Sky.quarter_beyond_linear`
- `ReceiverSkyLeafSquares.lean` · `QuantumLearning.Receiver.Decision.Sky.certificate_real`, `QuantumLearning.Receiver.Decision.Sky.certificate_complex`, `QuantumLearning.Receiver.Decision.Sky.unit_reverse`
- `ReceiverSkyLeafIdentity.lean` · `QuantumLearning.Receiver.Decision.Sky.charged_eval`, `QuantumLearning.Receiver.Decision.Sky.leaf_weight`, `QuantumLearning.Receiver.Decision.Sky.leaf_cross`
- `ReceiverSkyFourCorners.lean` · `QuantumLearning.Receiver.Decision.Sky.corner_unit`, `QuantumLearning.Receiver.Decision.Sky.corner_identity`, `QuantumLearning.Receiver.Decision.Sky.leaf_majorant`
- `ReceiverSkyWritten.lean` · `QuantumLearning.Receiver.Decision.Sky.combined_path`, `QuantumLearning.Receiver.Decision.Sky.scaled_path`, `QuantumLearning.Receiver.Decision.Sky.all_paths`
- `ReceiverSkyFreshEffect.lean` · `QuantumLearning.Receiver.Decision.Sky.fresh_outcome`, `QuantumLearning.Receiver.Decision.Sky.fresh_split`, `QuantumLearning.Receiver.Decision.Sky.append_fresh`
- `ReceiverSkyAdaptiveRecord.lean` · `QuantumLearning.Receiver.Decision.Sky.affine_total`, `QuantumLearning.Receiver.Decision.Sky.written_sum`, `QuantumLearning.Receiver.Decision.Sky.both_labels`
- `ReceiverSkyRecordGap.lean` · `QuantumLearning.Receiver.Decision.Sky.written_ceiling`, `QuantumLearning.Receiver.Decision.Sky.record_gap`
- `ReceiverSkyErrorSaving.lean` · `QuantumLearning.Receiver.Decision.Sky.memory_saves`, `QuantumLearning.Receiver.Decision.Sky.measurable_saving`
- `ReceiverSkyReadoutTree.lean` · `QuantumLearning.Receiver.Decision.Sky.extend_tree`, `QuantumLearning.Receiver.Decision.Sky.adaptive_readout_bound`, `QuantumLearning.Receiver.Decision.Sky.printed_error_percent`
- `ReceiverSkyBranchSum.lean` · `QuantumLearning.Receiver.Decision.Sky.sum_of_shadows`, `QuantumLearning.Receiver.Decision.Sky.answer_shadow`, `QuantumLearning.Receiver.Decision.Sky.qubit_is_answer`, `QuantumLearning.Receiver.Decision.Sky.sharp_branch_bound`
- `ReceiverSkyWorstPair.lean` · `QuantumLearning.Receiver.Decision.Sky.adverse_pair`, `QuantumLearning.Receiver.Decision.Sky.adverse_readout_pair`

### D352 · How I checked the calculations

**Guide** · Lines 6392–6392

Guide to independent calculations and the scope of formal verification.

### D353 · Exact certificates

**Computation** · Lines 6394–6395

Independent integer and rational verification scripts and related exact results.

- `GateTetraSeparation.lean` · `QuantumLearning.GateTetra.gate_real`, `QuantumLearning.GateTetra.rotation`, `QuantumLearning.GateTetra.outcomes_eq`, `QuantumLearning.GateTetra.sharp`, `QuantumLearning.GateTetra.separation`
- `GateTetraMillion.lean` · `QuantumLearning.GateTetra.mixed_valid`, `QuantumLearning.GateTetra.mixed_dominates`, `QuantumLearning.GateTetra.independent_faults`, `QuantumLearning.GateTetra.million`
- `OrderUniversal.lean` · `Phase.ThreeCalls.universal_two`
- `ReceiverUniqueTiming.lean` · `QuantumLearning.Receiver.alternative_value`, `QuantumLearning.Receiver.alternative_ceiling`, `QuantumLearning.Receiver.alternative_best`, `QuantumLearning.Receiver.alternative_normalized`, `QuantumLearning.Receiver.unique_fixed`
- `ReceiverDecisionDriftTable.lean` · `QuantumLearning.Receiver.Decision.Drift.fine_intervals`, `QuantumLearning.Receiver.Decision.Drift.half_intervals`, `QuantumLearning.Receiver.Decision.Drift.coarse_intervals`
- `ReceiverDecisionCutoffSummary.lean` · `QuantumLearning.Receiver.Decision.Drift.Cutoff.boundary`, `QuantumLearning.Receiver.Decision.Drift.Cutoff.boundaries`, `QuantumLearning.Receiver.Decision.Drift.Cutoff.fixed_error`
- `ReceiverLimitWorst.lean` · `QuantumLearning.Receiver.Robust.example_allowed`, `QuantumLearning.Receiver.Robust.worst_range`, `QuantumLearning.Receiver.Robust.worst_gain`
- `ReceiverOneBest.lean` · `QuantumLearning.Receiver.fullPrice_nonneg`, `QuantumLearning.Receiver.Protocol.every_bound`, `QuantumLearning.Receiver.protected_optimal_bound`, `QuantumLearning.Receiver.protected_exact`, `QuantumLearning.Receiver.one_best_readout`

### D354 · Circuits

**Computation** · Lines 6397–6398

Lean checks the 12,870 distinct placements in Figure 3a, the 26 histogram bins, the median of 28.2% and the maximum of 44.7%. The independent circuit trials and finite differences use phase.py and registers.py.

- `GuardedPhaseSharp.lean` · `QuantumLearning.GuardedPhase.independent_uniform`, `QuantumLearning.GuardedPhase.uniform_one`, `QuantumLearning.GuardedPhase.uniform_identity`, `QuantumLearning.GuardedPhase.uniform_formula`, `QuantumLearning.GuardedPhase.finite_sharp`, `QuantumLearning.GuardedPhase.factor_limit`, `QuantumLearning.GuardedPhase.universal_sharp`
- `StopBridgeCapacityUniversal.lean` · `Phase.MemorySchedule.Capacity.schedule`, `Phase.MemorySchedule.Capacity.no_loss`
- `PaperFigureRuns.lean` · `Phase.MemorySchedule.Timing.Figure.runs_mem`, `Phase.MemorySchedule.Timing.Figure.runs_nodup`, `Phase.MemorySchedule.Timing.Figure.runs_nonempty`, `Phase.MemorySchedule.Timing.Figure.calls_of_runs`
- `PaperFigureRoot.lean` · `Phase.MemorySchedule.Timing.Figure.checkedRoot_bounds`, `Phase.MemorySchedule.Timing.Figure.mesh_pos`, `Phase.MemorySchedule.Timing.Figure.progress_bounds`, `Phase.MemorySchedule.Timing.Figure.progress_initial`
- `PaperFigureScale.lean` · `Phase.MemorySchedule.Timing.Figure.decode_nonneg`, `Phase.MemorySchedule.Timing.Figure.step_square`, `Phase.MemorySchedule.Timing.Figure.step_inside`, `Phase.MemorySchedule.Timing.Figure.step_lipschitz`, `Phase.MemorySchedule.Timing.Figure.decode_add`, `Phase.MemorySchedule.Timing.Figure.next_segment`
- `PaperFigurePatterns.lean` · `Phase.MemorySchedule.Timing.Figure.prefix_order`, `Phase.MemorySchedule.Timing.Figure.cuts_injective`, `Phase.MemorySchedule.Timing.Figure.cuts_inventory`, `Phase.MemorySchedule.Timing.Figure.exact_schedules`, `Phase.MemorySchedule.Timing.Figure.unique_schedules`
- `PaperFigureWalk.lean` · `Phase.MemorySchedule.Timing.Figure.sweep_correct`, `Phase.MemorySchedule.Timing.Figure.scaled_id`, `Phase.MemorySchedule.Timing.Figure.ratio_16`, `Phase.MemorySchedule.Timing.Figure.fraction_bounds`
- `PaperFigureScore.lean` · `Phase.MemorySchedule.Timing.Figure.stamp_mono`, `Phase.MemorySchedule.Timing.Figure.stampR_mono`
- `PaperFigureWeights.lean` · `Phase.MemorySchedule.Timing.Figure.real_div_floor`, `Phase.MemorySchedule.Timing.Figure.stamp_scaled`, `Phase.MemorySchedule.Timing.Figure.weighted_bounds`
- `PaperFigureFloor.lean` · `Phase.MemorySchedule.Timing.Figure.lower_tally`
- `PaperFigureRoof.lean` · `Phase.MemorySchedule.Timing.Figure.upper_tally`
- `PaperFigureReduction.lean` · `Phase.MemorySchedule.Timing.Figure.first_sum`, `Phase.MemorySchedule.Timing.Figure.sum_runs`, `Phase.MemorySchedule.Timing.Figure.decompose_sum`, `Phase.MemorySchedule.Timing.Figure.terminal_step`, `Phase.MemorySchedule.Timing.Figure.advance_step`, `Phase.MemorySchedule.Timing.Figure.generated_sum`, `Phase.MemorySchedule.Timing.Figure.ordered_sum`, `Phase.MemorySchedule.Timing.Figure.plot_transform`, `Phase.MemorySchedule.Timing.Figure.bound_from_sums`, `Phase.MemorySchedule.Timing.Figure.squeeze_tally`
- `PaperFigureTotals.lean` · `Phase.MemorySchedule.Timing.Figure.length_runs`, `Phase.MemorySchedule.Timing.Figure.length_plot`, `Phase.MemorySchedule.Timing.Figure.above_cons`, `Phase.MemorySchedule.Timing.Figure.above_length`, `Phase.MemorySchedule.Timing.Figure.tally_structure`, `Phase.MemorySchedule.Timing.Figure.unpair`
- `PaperFigureValues.lean` · `Phase.MemorySchedule.Timing.Figure.plot_tally`, `Phase.MemorySchedule.Timing.Figure.decode_counts`, `Phase.MemorySchedule.Timing.Figure.plot_counts`, `Phase.MemorySchedule.Timing.Figure.from_equal_bounds`
- `PaperFigureColumns.lean` · `Phase.MemorySchedule.Timing.Figure.weight_step`, `Phase.MemorySchedule.Timing.Figure.index_cons`, `Phase.MemorySchedule.Timing.Figure.higher_step`, `Phase.MemorySchedule.Timing.Figure.higher_div`, `Phase.MemorySchedule.Timing.Figure.index_digit`
- `PaperFigureHistogram.lean` · `Phase.MemorySchedule.Timing.Figure.plot_histogram`, `Phase.MemorySchedule.Timing.Figure.bin_interval`, `Phase.MemorySchedule.Timing.Figure.value_nonnegative`, `Phase.MemorySchedule.Timing.Figure.histogramBin_eq`, `Phase.MemorySchedule.Timing.Figure.figure_three_a`
- `PaperFigureRank.lean` · `Phase.MemorySchedule.Timing.Figure.ranked_perm`, `Phase.MemorySchedule.Timing.Figure.ranked_mono`, `Phase.MemorySchedule.Timing.Figure.get_mono`, `Phase.MemorySchedule.Timing.Figure.rank_test`, `Phase.MemorySchedule.Timing.Figure.rank_fraction`
- `PaperFigureMedian.lean` · `Phase.MemorySchedule.Timing.Figure.sample_test`, `Phase.MemorySchedule.Timing.Figure.middle_values`, `Phase.MemorySchedule.Timing.Figure.rounded_median`, `Phase.MemorySchedule.Timing.Figure.median_figure`
- `PaperFigureBest.lean` · `Phase.MemorySchedule.Timing.Figure.last_is_best`, `Phase.MemorySchedule.Timing.Figure.rounded_best`, `Phase.MemorySchedule.Timing.Figure.best_figure`

### D355 · Stopping

**Computation** · Lines 6400–6401

Lean verifies the limiting probability and coefficient to 14 decimal places. At half-separation 0.0001 the largest discrepancy over the 402 tested settings occurs at p = 0.28 and t = 0, for both the exact formulas and the saved columns. The error in the saved direct value is at most 1.2 × 10⁻¹⁵. The random lists and budget enumerations come from stopping.py.

- `ResetBridgeTangentDecimal.lean` · `QuantumLearning.GatePair.Three.refined_root`, `QuantumLearning.GatePair.Three.probability_decimal`, `QuantumLearning.GatePair.Three.coefficient_decimal`
- `ResetBridgeFiniteAngle.lean` · `QuantumLearning.GatePair.Three.FiniteTest.square`, `QuantumLearning.GatePair.Three.FiniteTest.cosine_bounds`, `QuantumLearning.GatePair.Three.FiniteTest.two`, `QuantumLearning.GatePair.Three.FiniteTest.cosine2_bounds`, `QuantumLearning.GatePair.Three.FiniteTest.sine_ratio_bounds`, `QuantumLearning.GatePair.Three.FiniteTest.double_sine_bounds`, `QuantumLearning.GatePair.Three.FiniteTest.deficit_bounds`
- `ResetBridgeFiniteEarly.lean` · `QuantumLearning.GatePair.Three.FiniteTest.feasible`, `QuantumLearning.GatePair.Three.FiniteTest.early_bounds`, `QuantumLearning.GatePair.Three.FiniteTest.inside_bounds`
- `ResetBridgeFiniteTaylor.lean` · `QuantumLearning.GatePair.Three.FiniteTest.sine_upper`, `QuantumLearning.GatePair.Three.FiniteTest.half_square`, `QuantumLearning.GatePair.Three.FiniteTest.deficit_second`, `QuantumLearning.GatePair.Three.FiniteTest.cosine_upper`, `QuantumLearning.GatePair.Three.FiniteTest.sine_upper_bounds`
- `ResetBridgeFiniteOverlap.lean` · `QuantumLearning.GatePair.Three.FiniteTest.early_tight`, `QuantumLearning.GatePair.Three.FiniteTest.inside_tight`, `QuantumLearning.GatePair.Three.FiniteTest.cost_bounds`
- `ResetBridgeFiniteLate.lean` · `QuantumLearning.GatePair.Three.FiniteTest.late_bounds`
- `ResetBridgeFiniteChecks.lean` · `QuantumLearning.GatePair.Three.FiniteTest.scaled_nonneg`
- `ResetBridgeFiniteScale.lean` · `QuantumLearning.GatePair.Three.FiniteTest.domain_transfer`, `QuantumLearning.GatePair.Three.FiniteTest.inside_transfer`, `QuantumLearning.GatePair.Three.FiniteTest.early_transfer`, `QuantumLearning.GatePair.Three.FiniteTest.late_transfer`
- `ResetBridgeFiniteColumns.lean` · `QuantumLearning.GatePair.Three.FiniteTest.limit_transfer`, `QuantumLearning.GatePair.Three.FiniteTest.columns_transfer`, `QuantumLearning.GatePair.Three.FiniteTest.gap_transfer`, `QuantumLearning.GatePair.Three.FiniteTest.rest_transfer`, `QuantumLearning.GatePair.Three.FiniteTest.peak_transfer`
- `ResetBridgeFiniteExact.lean` · `QuantumLearning.GatePair.Three.FiniteTest.calibration`, `QuantumLearning.GatePair.Three.FiniteTest.scaled_finite`
- `ResetBridgeFiniteAgreement.lean` · `QuantumLearning.GatePair.Three.FiniteTest.scaled_limit`, `QuantumLearning.GatePair.Three.FiniteTest.agreement`
- `ResetBridgeFiniteWorst.lean` · `QuantumLearning.GatePair.Three.FiniteTest.exact_peak`, `QuantumLearning.GatePair.Three.FiniteTest.away`, `QuantumLearning.GatePair.Three.FiniteTest.maximal`
- `ResetBridgeFiniteRowsA.lean` · `QuantumLearning.GatePair.Three.FiniteTest.checkedA`
- `ResetBridgeFiniteRowsB.lean` · `QuantumLearning.GatePair.Three.FiniteTest.checkedB`, `QuantumLearning.GatePair.Three.FiniteTest.contains_peak`
- `ResetBridgeFiniteRowsC.lean` · `QuantumLearning.GatePair.Three.FiniteTest.checkedC`
- `ResetBridgeFiniteRowsD.lean` · `QuantumLearning.GatePair.Three.FiniteTest.checkedD`
- `ResetBridgeFiniteRowsE.lean` · `QuantumLearning.GatePair.Three.FiniteTest.checkedE`
- `ResetBridgeFiniteRowsF.lean` · `QuantumLearning.GatePair.Three.FiniteTest.checkedF`
- `ResetBridgeFiniteReport.lean` · `QuantumLearning.GatePair.Three.FiniteTest.size`, `QuantumLearning.GatePair.Three.FiniteTest.validated`, `QuantumLearning.GatePair.Three.FiniteTest.reported_bounds`, `QuantumLearning.GatePair.Three.FiniteTest.sharpest_row`

### D356 · Certification

**Computation** · Lines 6403–6404

The chain rule holds for finite records with an outcome-dependent second experiment. The 477 comparisons, the quadrature and the discrepancies are numerical checks.

- `StopBridgeEntropyChain.lean` · `Phase.Certification.Integrated.Transcript.chain`

### D357 · The field probe

**Computation** · Lines 6406–6407

Numerical Fock cutoff and simulated allocation runs in fields.py.

- `LearnBridgeParitySettings.lean` · `QuantumLearning.Stationary.Wick.Readout.Budget.reconstruct`
- `LearnBridgeSurveyBudget.lean` · `QuantumLearning.Stationary.Wick.Readout.Plan.means`

### D358 · Source and trajectories

**Computation** · Lines 6409–6410

Lean checks the table and source differences from the stored columns. Regenerating these samples from the ephemeris and integrating the five Kerr trajectories are separate calculations.

- `DustFieldPointwise.lean` · `QuantumLearning.Receiver.Grain.Field.two_calculations`
- `DustExchange.lean` · `QuantumLearning.Receiver.Grain.impact_result`
- `KerrExperiment.lean` · `QuantumLearning.Tidal.Flow.two_outcomes`
- `DustFieldAttribution.lean` · `QuantumLearning.Receiver.Grain.Field.deleted_source`
- `DustFieldEnergies.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.grid_size`, `QuantumLearning.Receiver.Grain.Field.Samples.template_columns`, `QuantumLearning.Receiver.Grain.Field.Samples.earth_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.orbit_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.orbitDelta_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.coarseDelta_energy`, `QuantumLearning.Receiver.Grain.Field.Samples.forceDelta_energy`
- `DustFieldComparisons.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.earth_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.planet_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.resolved_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.orbitDelta_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.coarseDelta_rms`, `QuantumLearning.Receiver.Grain.Field.Samples.forceDelta_rms`
- `DustFieldReported.lean` · `QuantumLearning.Receiver.Grain.Field.Samples.enclosed`, `QuantumLearning.Receiver.Grain.Field.Samples.satellite_table`, `QuantumLearning.Receiver.Grain.Field.Samples.source_variations`
- `KerrMetricRun.lean` · `QuantumLearning.Tidal.Flow.Timing.final_time_differences`, `QuantumLearning.Tidal.Flow.Timing.turn_brackets`, `QuantumLearning.Tidal.Flow.Timing.final_turn_differences`
- `KerrFiveClocks.lean` · `QuantumLearning.Tidal.Flow.Timing.first_return`, `QuantumLearning.Tidal.Flow.Timing.first_crossing`, `QuantumLearning.Tidal.Flow.Timing.all_five_clocks`, `QuantumLearning.Tidal.Flow.Timing.reported_days`

### D359 · One exposure

**Guide** · Lines 6412–6415

Summary of the scope of the one-exposure proofs.

- `ReceiverDecisionUniversal.lean` · `QuantumLearning.Receiver.Decision.one_qubit`
- `ReceiverDecisionSignOptimal.lean` · `QuantumLearning.Receiver.Decision.both_signs`
- `ReceiverDecisionCircleHistory.lean` · `QuantumLearning.Receiver.Decision.same_radiation`

### D360 · Formal scope

**Guide** · Lines 6417–6418

Closing scope note. Bibliographic entries that follow are excluded from the mathematical claims.

- `DustPast.lean` · `QuantumLearning.Receiver.Grain.solar_history`
- `DustDisplacement.lean` · `QuantumLearning.Receiver.Grain.concrete_motion`
- `DustFocusLaw.lean` · `QuantumLearning.Receiver.Grain.Focus.focusing`
- `DustExchange.lean` · `QuantumLearning.Receiver.Grain.impact_result`
- `KerrExperiment.lean` · `QuantumLearning.Tidal.Flow.two_outcomes`
- `DustOrientation.lean` · `QuantumLearning.Receiver.Grain.Population.no_sign_rule`
- `ReceiverOneBest.lean` · `QuantumLearning.Receiver.one_best_readout`
- `ReceiverJacobiRedesign.lean` · `QuantumLearning.Receiver.Robust.Jacobi.change_of_source`

