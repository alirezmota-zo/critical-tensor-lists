import CritTensor
import Counter
import UniformList
import Certified
import AllPowers
import Arc
import Articulation
import ArticulationCheck
import Asymptotic
import AttainedExcess
import Attainment
import Cone
import Count6
import Count6Central
import Count6Tilt
import CrossRegimes
import Curve6
import Dense6
import EndpointJoint
import EndpointLower
import EndpointMass
import EndpointMinimum
import EndpointPacking
import EndpointPadding
import EndpointPhase
import EndpointSlope
import EndpointUpper
import Exact6
import Final6
import Flower6
import Gap
import GeometricEntropy
import Inflation
import InverseTiny6
import Invert6
import Localized
import Lower6
import LowerGrid6
import LowerMass6
import LowerParam6
import LowerTrial6
import Mesh
import Moving6
import Operational
import Optimum
import Packet
import PhysicalCover
import Portal
import Rates
import RidgeSum6
import Scalar6
import Scalar6Base
import Scalar6Gap
import Scalar6Square
import ScalarTiny6
import Select
import SharpCount6
import SharpInverse6
import SharpLocal6
import SharpPrice6
import SharpScalar6
import SharpUpper6
import SharpWindow6
import TensorCount
import Theorem6
import TinyLower6
import TinyParam6
import TinyPressure6
import Transport
import U6
import U6Adaptive
import U6Boxes
import U6Est
import U6Grid
import U6Mesh
import U6Sharp
import U6Small
import UniformTiny6
import Upper
import VectorCut
import Weighted
import Words
import AuditBridge
import OperationalInverse
import PhysArc
import PhysBound
import PhysBudgets
import PhysControl
import PhysCover
import PhysCoverCost
import PhysCoverGrid
import PhysCoverMesh
import PhysCoverStep
import PhysDefs
import PhysDense
import PhysDual
import PhysInverse
import PhysLimit
import PhysMain
import PhysMass
import PhysNet
import PhysOperational
import PhysOptimal
import PhysPrice
import PhysScalar
import PhysScalarCell
import PhysScalarGap
import PhysScalarPoly
import PhysScalarReady
import PhysSum
import PhysTilt
import PhysUpper
import R4Compare
import R4Inverse
import Retained
import WideCover
import WideDefs
import WideInverse
import WideMain
import WideShell
import WideTilt
import WideUpper
import WideWindow
#print axioms ArcCost.dominate
#print axioms ArcCost.tally
#print axioms ArcCost.payWords
#print axioms ArcCost.cross
#print axioms ArcCost.disk
#print axioms ArcCost.arcsupport
#print axioms ArcCost.support
#print axioms ArcCost.corners
#print axioms ArcCost.SquareTree
#print axioms ArcCost.SquareBuild.mem
#print axioms ArcCost.SquareBuild.constant
#print axioms ArcCost.SquareBuild.splice
#print axioms ArcCost.SquareBuild.isolate
#print axioms ArcCost.SquareBuild.rotate
#print axioms ArcCost.SquareTree.connected
#print axioms ArcCost.SquareTree.cut
#print axioms ArcCost.arcDirection
#print axioms ArcCost.SquareTree.placeReal
#print axioms ArcCost.SquareTree.place
#print axioms ArcCost.SquareTree.nontrivial
#print axioms ArcCost.ArticulationCheck.A
#print axioms ArcCost.ArticulationCheck.B
#print axioms ArcCost.ArticulationCheck.C
#print axioms ArcCost.ArticulationCheck.D
#print axioms ArcCost.ArticulationCheck.q
#print axioms ArcCost.ArticulationCheck.twoSquares
#print axioms ArcCost.ArticulationCheck.twoNorms
#print axioms ArcCost.charge
#print axioms ArcCost.priceBox
#print axioms ArcCost.mass
#print axioms ArcCost.paidOne
#print axioms ArcCost.paidBox
#print axioms ArcCost.fit
#print axioms ArcCost.asymptoticSupply
#print axioms ArcCost.Endpoint.Physical.excess
#print axioms ArcCost.Endpoint.Physical.all
#print axioms ArcCost.Endpoint.Physical.mono
#print axioms ArcCost.Endpoint.Physical.attained
#print axioms ArcCost.Endpoint.Physical.excess_iff
#print axioms ArcCost.Endpoint.Physical.C₀_pos
#print axioms ArcCost.Endpoint.Physical.implementation
#print axioms ArcCost.BoxAt
#print axioms ArcCost.Table
#print axioms ArcCost.ceilingBox
#print axioms ArcCost.bounded
#print axioms ArcCost.closedCover
#print axioms ArcCost.closedBudget
#print axioms ArcCost.scale
#print axioms ArcCost.composition
#print axioms ArcCost.gridCost
#print axioms ArcCost.intervalMass
#print axioms ArcCost.shell
#print axioms ArcCost.Endpoint.atypical
#print axioms ArcCost.Endpoint.atypicalUniform
#print axioms ArcCost.Endpoint.atypicalBound
#print axioms ArcCost.Endpoint.starsBound
#print axioms ArcCost.Endpoint.centerEstimate
#print axioms ArcCost.Endpoint.sharpComps
#print axioms ArcCost.Endpoint.secondPartial
#print axioms ArcCost.Endpoint.secondLimit
#print axioms ArcCost.Endpoint.smallTilt
#print axioms IndependentR4.balancedLinear
#print axioms IndependentR4.balancedGap
#print axioms IndependentR4.examplePrice
#print axioms IndependentR4.match34
#print axioms IndependentR4.price99
#print axioms IndependentR4.entropy4
#print axioms IndependentR4.threeBit
#print axioms IndependentR4.constantRate
#print axioms IndependentR4.lowBudgetFailure
#print axioms IndependentR4.criticalBudgetSuccess
#print axioms IndependentR4.highBudgetSuccess
#print axioms ArcCost.Endpoint.Physical.coeff6
#print axioms ArcCost.Endpoint.Physical.c6
#print axioms ArcCost.Endpoint.Physical.c6_pos
#print axioms ArcCost.Endpoint.Physical.coeff6_cont
#print axioms ArcCost.Endpoint.Physical.coeff6_zero
#print axioms ArcCost.Endpoint.Physical.curvature6
#print axioms ArcCost.Endpoint.Physical.expansion6
#print axioms ArcCost.Endpoint.Physical.c6_lower
#print axioms ArcCost.Endpoint.Physical.c6_upper
#print axioms ArcCost.Endpoint.Physical.limit6
#print axioms IndependentR4.c6_34
#print axioms IndependentR4.constant6_34
#print axioms ArcCost.Endpoint.dense6
#print axioms ArcCost.Endpoint.entropy_pos
#print axioms ArcCost.Endpoint.scaleBound
#print axioms ArcCost.Endpoint.indexBound
#print axioms ArcCost.Endpoint.upper
#print axioms ArcCost.Endpoint.joint
#print axioms ArcCost.Endpoint.scaleGap
#print axioms ArcCost.Endpoint.logLower
#print axioms ArcCost.Endpoint.lower
#print axioms ArcCost.Endpoint.Vec
#print axioms ArcCost.Endpoint.cube
#print axioms ArcCost.Endpoint.rectVolume
#print axioms ArcCost.Endpoint.cubeVolume
#print axioms ArcCost.Endpoint.cubeIntegral
#print axioms ArcCost.Endpoint.shell
#print axioms ArcCost.Endpoint.shell_finite
#print axioms ArcCost.Endpoint.shellMass
#print axioms ArcCost.Endpoint.pull
#print axioms ArcCost.Endpoint.push
#print axioms ArcCost.Endpoint.pull_mem
#print axioms ArcCost.Endpoint.push_mem
#print axioms ArcCost.Endpoint.entropy
#print axioms ArcCost.Endpoint.sharp
#print axioms ArcCost.Endpoint.rectMass
#print axioms ArcCost.Endpoint.sizes
#print axioms ArcCost.Endpoint.countLog
#print axioms ArcCost.Endpoint.coverExists
#print axioms ArcCost.Endpoint.minimumLaw
#print axioms ArcCost.Endpoint.endpointJoint
#print axioms ArcCost.Endpoint.entropy_eq
#print axioms ArcCost.Endpoint.transition
#print axioms ArcCost.Endpoint.hits
#print axioms ArcCost.Endpoint.active
#print axioms ArcCost.Endpoint.mem_active
#print axioms ArcCost.Endpoint.linearCost
#print axioms ArcCost.Endpoint.oneScale
#print axioms ArcCost.Endpoint.distinctScale
#print axioms ArcCost.Endpoint.packing
#print axioms ArcCost.Endpoint.concentrated
#print axioms ArcCost.Endpoint.append
#print axioms ArcCost.Endpoint.padding
#print axioms ArcCost.Endpoint.depth
#print axioms ArcCost.Endpoint.cap
#print axioms ArcCost.Endpoint.depth_cap
#print axioms ArcCost.Endpoint.cap_depth
#print axioms ArcCost.Endpoint.cap_anti
#print axioms ArcCost.Endpoint.cap_zero
#print axioms ArcCost.Endpoint.Joint
#print axioms ArcCost.Endpoint.below
#print axioms ArcCost.Endpoint.spend
#print axioms ArcCost.Endpoint.above
#print axioms ArcCost.Endpoint.critical
#print axioms ArcCost.Endpoint.Physical.κ
#print axioms ArcCost.Endpoint.Physical.Z
#print axioms ArcCost.Endpoint.Physical.C₀
#print axioms ArcCost.Endpoint.Physical.y
#print axioms ArcCost.Endpoint.Physical.zOf
#print axioms ArcCost.Endpoint.Physical.g
#print axioms ArcCost.Endpoint.Physical.h
#print axioms ArcCost.Endpoint.Physical.OnArc
#print axioms ArcCost.Endpoint.Physical.P_pos
#print axioms ArcCost.Endpoint.Physical.Z_pos
#print axioms ArcCost.Endpoint.Physical.κ_gt
#print axioms ArcCost.Endpoint.Physical.y_zOf
#print axioms ArcCost.Endpoint.Physical.zOf_y
#print axioms ArcCost.Endpoint.Physical.y_strict
#print axioms ArcCost.Endpoint.Physical.zOf_mem
#print axioms ArcCost.Endpoint.Physical.y_mem
#print axioms ArcCost.Endpoint.Physical.onArc
#print axioms ArcCost.Endpoint.Physical.g_zOf
#print axioms ArcCost.Endpoint.Physical.arc_iff
#print axioms ArcCost.Endpoint.Physical.g_strict
#print axioms ArcCost.Endpoint.Physical.inBox
#print axioms ArcCost.Endpoint.Physical.price
#print axioms ArcCost.Endpoint.Physical.g_zero
#print axioms ArcCost.Endpoint.Physical.h_zero
#print axioms ArcCost.Endpoint.Physical.secant
#print axioms ArcCost.Endpoint.Physical.secant_zero
#print axioms ArcCost.Endpoint.Physical.secant_cont
#print axioms ArcCost.Endpoint.Physical.secant_identity
#print axioms ArcCost.Endpoint.Physical.support
#print axioms ArcCost.Endpoint.Physical.slopes
#print axioms ArcCost.Endpoint.Physical.joint
#print axioms ArcCost.Endpoint.comps
#print axioms ArcCost.Endpoint.compWeight
#print axioms ArcCost.Endpoint.compCount
#print axioms ArcCost.Endpoint.scales
#print axioms ArcCost.Endpoint.mesh
#print axioms ArcCost.Endpoint.roundScale
#print axioms ArcCost.Endpoint.Index
#print axioms ArcCost.Endpoint.upperCover
#print axioms ArcCost.Endpoint.Physical.exactPower6
#print axioms ArcCost.Endpoint.Physical.implementation6
#print axioms IndependentR4.critical34
#print axioms ArcCost.Endpoint.logCube6
#print axioms ArcCost.Endpoint.Physical.secondOrder6
#print axioms ArcCost.Endpoint.Physical.logLog6
#print axioms ArcCost.Resolution.Flower.V
#print axioms ArcCost.Resolution.Flower.hub
#print axioms ArcCost.Resolution.Flower.leg
#print axioms ArcCost.Resolution.Flower.seen
#print axioms ArcCost.Resolution.Flower.shape
#print axioms ArcCost.Resolution.Flower.injective
#print axioms ArcCost.Resolution.Flower.build
#print axioms ArcCost.Resolution.Flower.tree
#print axioms ArcCost.directions
#print axioms ArcCost.satellite
#print axioms ArcCost.gap
#print axioms ArcCost.inflate
#print axioms ArcCost.Endpoint.geom
#print axioms ArcCost.Endpoint.geometricEntropy
#print axioms ArcCost.Endpoint.lowSlope
#print axioms ArcCost.Endpoint.reciprocal
#print axioms ArcCost.Endpoint.highSlope
#print axioms ArcCost.Geometry
#print axioms ArcCost.inflated
#print axioms ArcCost.margin
#print axioms ArcCost.inflatedCover
#print axioms ArcCost.priceInflation
#print axioms ArcCost.Endpoint.Physical.scaledThreshold6
#print axioms ArcCost.Endpoint.Physical.bounded6
#print axioms ArcCost.Endpoint.Physical.surplus6
#print axioms ArcCost.Endpoint.center6
#print axioms ArcCost.Endpoint.loss6
#print axioms ArcCost.Endpoint.Physical.curve6
#print axioms ArcCost.Endpoint.Physical.E6
#print axioms ArcCost.Endpoint.Physical.invert6
#print axioms ArcCost.Endpoint.Physical.invertLimit6
#print axioms ArcCost.W
#print axioms ArcCost.totalDemand
#print axioms ArcCost.Marks
#print axioms ArcCost.Fits
#print axioms ArcCost.cutSides
#print axioms ArcCost.cutDrift
#print axioms ArcCost.Endpoint.nearCriticalLower
#print axioms ArcCost.Endpoint.incompatible6
#print axioms ArcCost.Endpoint.price6
#print axioms ArcCost.Endpoint.gap6
#print axioms ArcCost.Endpoint.bounds6
#print axioms ArcCost.Endpoint.sparse6
#print axioms ArcCost.Endpoint.gridBound6
#print axioms ArcCost.Endpoint.dev6
#print axioms ArcCost.Endpoint.dev6_nonneg
#print axioms ArcCost.Endpoint.stress
#print axioms ArcCost.Endpoint.imageBox6
#print axioms ArcCost.Endpoint.pressure6
#print axioms ArcCost.Endpoint.rate6
#print axioms ArcCost.Endpoint.rate6_pos
#print axioms ArcCost.Endpoint.optimized6
#print axioms ArcCost.Endpoint.min6
#print axioms ArcCost.Endpoint.gridCard6
#print axioms ArcCost.Endpoint.start6
#print axioms ArcCost.Endpoint.trials6
#print axioms ArcCost.Endpoint.manyPrices6
#print axioms ArcCost.round
#print axioms ArcCost.cap
#print axioms ArcCost.Pair
#print axioms ArcCost.available
#print axioms ArcCost.Choices
#print axioms ArcCost.left
#print axioms ArcCost.right
#print axioms ArcCost.meshExists
#print axioms ArcCost.inhabitedChoices
#print axioms ArcCost.coveredPacket
#print axioms ArcCost.Endpoint.uniform6
#print axioms ArcCost.Endpoint.moving6
#print axioms ArcCost.Endpoint.scaleCount6
#print axioms ArcCost.Endpoint.log6_top
#print axioms ArcCost.Endpoint.log6_small
#print axioms ArcCost.Endpoint.countCritical6
#print axioms ArcCost.Endpoint.Physical.critical6
#print axioms ArcCost.Endpoint.Physical.deficit6
#print axioms ArcCost.Endpoint.Physical.polynomial6
#print axioms ArcCost.Fixed
#print axioms ArcCost.Flexible
#print axioms ArcCost.Capped
#print axioms ArcCost.treeGeometry
#print axioms ArcCost.soften
#print axioms ArcCost.necessary
#print axioms ArcCost.sufficient
#print axioms ArcCost.operational
#print axioms ArcCost.capped
#print axioms ArcCost.optimum
#print axioms ArcCost.boxMono
#print axioms ArcCost.leastBox
#print axioms ArcCost.exactMinimum
#print axioms ArcCost.witness
#print axioms ArcCost.Spec
#print axioms ArcCost.realize
#print axioms ArcCost.bit
#print axioms ArcCost.bitPrice
#print axioms ArcCost.want
#print axioms ArcCost.give
#print axioms ArcCost.Mesh
#print axioms ArcCost.price
#print axioms ArcCost.val_le
#print axioms ArcCost.packet
#print axioms ArcCost.Endpoint.Physical.fromDemands
#print axioms ArcCost.Endpoint.Physical.matchOn
#print axioms ArcCost.Endpoint.Physical.feasible
#print axioms ArcCost.Endpoint.Physical.fiber
#print axioms ArcCost.Endpoint.Physical.ends
#print axioms ArcCost.Endpoint.Physical.costZero
#print axioms ArcCost.Endpoint.Physical.toIntervals
#print axioms ArcCost.Endpoint.Physical.fromIntervals
#print axioms ArcCost.Endpoint.Physical.intervals
#print axioms ArcCost.diagonals
#print axioms ArcCost.demand
#print axioms ArcCost.offer
#print axioms ArcCost.first
#print axioms ArcCost.second
#print axioms ArcCost.pay
#print axioms ArcCost.logbits
#print axioms ArcCost.encodeCost
#print axioms ArcCost.wireClass
#print axioms ArcCost.netBits
#print axioms ArcCost.targetClass
#print axioms ArcCost.supplyClass
#print axioms ArcCost.Scheme
#print axioms ArcCost.actualSupply
#print axioms ArcCost.Endpoint.noZero
#print axioms ArcCost.Endpoint.countFits
#print axioms ArcCost.Endpoint.Physical.positive
#print axioms ArcCost.Endpoint.Physical.threshold
#print axioms ArcCost.Endpoint.Physical.phases
#print axioms ArcCost.Endpoint.ridgeSumSharp6
#print axioms ArcCost.Endpoint.ridgeSum6
#print axioms ArcCost.Endpoint.scalar6_explicit
#print axioms ArcCost.Endpoint.scalar6
#print axioms ArcCost.Endpoint.poly6
#print axioms ArcCost.Endpoint.tail6
#print axioms ArcCost.Endpoint.tail6_cont
#print axioms ArcCost.Endpoint.tail6_nonneg
#print axioms ArcCost.Endpoint.tail6_anti
#print axioms ArcCost.Endpoint.tail6_zero
#print axioms ArcCost.Endpoint.tail6_stop
#print axioms ArcCost.Endpoint.widthGap6
#print axioms ArcCost.Endpoint.quadraticGap6
#print axioms ArcCost.Endpoint.squareLoss6
#print axioms ArcCost.Endpoint.rawGap6
#print axioms ArcCost.Endpoint.ridge6
#print axioms ArcCost.Endpoint.ridge6_nonneg
#print axioms ArcCost.Endpoint.ridgeClip6
#print axioms ArcCost.Endpoint.ridgeExplicit6
#print axioms ArcCost.Endpoint.ridgeBound6
#print axioms ArcCost.TC
#print axioms ArcCost.NP
#print axioms ArcCost.cl
#print axioms ArcCost.clplus
#print axioms ArcCost.cltimes
#print axioms ArcCost.clsum
#print axioms ArcCost.tsum
#print axioms ArcCost.tprod
#print axioms ArcCost.tpow
#print axioms ArcCost.exponent
#print axioms ArcCost.scalar
#print axioms ArcCost.Connected
#print axioms ArcCost.sides
#print axioms ArcCost.selector
#print axioms ArcCost.supply
#print axioms ArcCost.supply_mono
#print axioms ArcCost.supply_add
#print axioms ArcCost.selectorPaid
#print axioms ArcCost.packProd
#print axioms ArcCost.any_term
#print axioms ArcCost.Endpoint.exactAtypical6
#print axioms ArcCost.Endpoint.Physical.invertSharp6
#print axioms ArcCost.Endpoint.sharpPressure6
#print axioms ArcCost.Endpoint.cubicArc6
#print axioms ArcCost.Endpoint.localSize6
#print axioms ArcCost.Endpoint.localGrid6
#print axioms ArcCost.Endpoint.optimizePrice6
#print axioms ArcCost.Endpoint.sourceSharp6
#print axioms ArcCost.Endpoint.sharpSurplus6
#print axioms ArcCost.Endpoint.sharpSquare6
#print axioms ArcCost.Endpoint.sharpExp6
#print axioms ArcCost.Endpoint.sharpRaw6
#print axioms ArcCost.Endpoint.exactScalar6
#print axioms ArcCost.Endpoint.U6.logCube6
#print axioms ArcCost.Endpoint.U6.cubicWidth6
#print axioms ArcCost.Endpoint.U6.widthPos6
#print axioms ArcCost.Endpoint.U6.windowPrices6
#print axioms ArcCost.Endpoint.U6.variableRate6
#print axioms ArcCost.Endpoint.U6.meshBound6
#print axioms ArcCost.Endpoint.U6.fixedMesh6
#print axioms ArcCost.Endpoint.exactUpper6
#print axioms ArcCost.Endpoint.sharpTrials6
#print axioms ArcCost.Endpoint.exactLower6
#print axioms ArcCost.Endpoint.sharpWindow6
#print axioms ArcCost.Endpoint.Physical.precise6
#print axioms ArcCost.Endpoint.Physical.tensorSizes
#print axioms ArcCost.Endpoint.Physical.tensorSizes_eq
#print axioms ArcCost.Endpoint.Physical.uniformTensorCount
#print axioms ArcCost.Endpoint.Physical.attainmentAndThreshold
#print axioms ArcCost.Endpoint.allCounts6
#print axioms ArcCost.Endpoint.band6
#print axioms ArcCost.Endpoint.ridgeBudget6
#print axioms ArcCost.Endpoint.dyadicPressure6
#print axioms ArcCost.Endpoint.tinyTrial6
#print axioms ArcCost.Endpoint.dyadic6
#print axioms ArcCost.Endpoint.penalty6
#print axioms ArcCost.Endpoint.ridgeScale6
#print axioms ArcCost.Endpoint.ridgeProduct6
#print axioms ArcCost.Endpoint.pressureRidge6
#print axioms ArcCost.net
#print axioms ArcCost.length
#print axioms ArcCost.forwarding
#print axioms ArcCost.nz
#print axioms ArcCost.netPrice
#print axioms ArcCost.moveCost
#print axioms ArcCost.selectTerm
#print axioms ArcCost.transportConverse
#print axioms ArcCost.Endpoint.U6.lowLog
#print axioms ArcCost.Endpoint.U6.lowLogNat
#print axioms ArcCost.Endpoint.U6.pickMoment
#print axioms ArcCost.Endpoint.U6.window
#print axioms ArcCost.Endpoint.nearCriticalUpper
#print axioms ArcCost.Endpoint.criticalUpper
#print axioms ArcCost.Endpoint.U6.radius_nonneg
#print axioms ArcCost.Endpoint.U6.radiusPrice
#print axioms ArcCost.Endpoint.U6.adaptivePrice
#print axioms ArcCost.Endpoint.U6.AdaptiveBoxes
#print axioms ArcCost.Endpoint.U6.adaptiveCover
#print axioms ArcCost.Endpoint.U6.adaptiveSize
#print axioms ArcCost.Endpoint.U6.discard
#print axioms ArcCost.Endpoint.U6.rare
#print axioms ArcCost.Endpoint.U6.Pick
#print axioms ArcCost.Endpoint.U6.units
#print axioms ArcCost.Endpoint.U6.Boxes
#print axioms ArcCost.Endpoint.U6.chooseComp
#print axioms ArcCost.Endpoint.U6.price
#print axioms ArcCost.Endpoint.U6.meshCover
#print axioms ArcCost.Endpoint.U6.coverSize
#print axioms ArcCost.Endpoint.U6.core
#print axioms ArcCost.Endpoint.U6.ordinaryCount
#print axioms ArcCost.Endpoint.U6.rareCount
#print axioms ArcCost.Endpoint.U6.rawEstimate
#print axioms ArcCost.Endpoint.U6.quota
#print axioms ArcCost.Endpoint.U6.estimate
#print axioms ArcCost.Endpoint.U6.extendComp
#print axioms ArcCost.Endpoint.U6.capShift
#print axioms ArcCost.Endpoint.U6.step
#print axioms ArcCost.Endpoint.U6.tiers
#print axioms ArcCost.Endpoint.U6.step_pos
#print axioms ArcCost.Endpoint.U6.stepBound
#print axioms ArcCost.Endpoint.U6.tierBound
#print axioms ArcCost.Endpoint.U6.roundTier
#print axioms ArcCost.Endpoint.U6.monotoneNet
#print axioms ArcCost.Endpoint.U6.stretch
#print axioms ArcCost.Endpoint.U6.stretchDiff
#print axioms ArcCost.Endpoint.U6.stretchMono
#print axioms ArcCost.Endpoint.U6.stretchBounds
#print axioms ArcCost.Endpoint.U6.meshConst
#print axioms ArcCost.Endpoint.U6.meshConst_pos
#print axioms ArcCost.Endpoint.U6.stretchDistance
#print axioms ArcCost.Endpoint.U6.radius
#print axioms ArcCost.Endpoint.U6.ScaleNet
#print axioms ArcCost.Endpoint.U6.stretchRadius
#print axioms ArcCost.Endpoint.U6.adaptiveMesh
#print axioms ArcCost.Endpoint.U6.adaptiveEstimate
#print axioms ArcCost.Endpoint.U6.adaptiveWindow
#print axioms ArcCost.Endpoint.adaptiveCriticalUpper
#print axioms ArcCost.Endpoint.sharpUpper6
#print axioms ArcCost.Endpoint.U6.proj
#print axioms ArcCost.Endpoint.U6.projLt
#print axioms ArcCost.Endpoint.U6.projRange
#print axioms ArcCost.Endpoint.U6.projDiff
#print axioms ArcCost.Endpoint.U6.quadConst
#print axioms ArcCost.Endpoint.U6.quadConst_pos
#print axioms ArcCost.Endpoint.U6.quadBound
#print axioms ArcCost.Endpoint.U6.tinyConst
#print axioms ArcCost.Endpoint.U6.tinyConst_pos
#print axioms ArcCost.Endpoint.U6.projRadius
#print axioms ArcCost.Endpoint.U6.tinyMesh
#print axioms ArcCost.Endpoint.tinyUpper6
#print axioms ArcCost.Endpoint.tinyLower6
#print axioms ArcCost.Endpoint.tiny6
#print axioms ArcCost.reserve
#print axioms ArcCost.overhead
#print axioms ArcCost.budgetBlock
#print axioms ArcCost.restrictions
#print axioms ArcCost.wt
#print axioms ArcCost.wireTotal
#print axioms ArcCost.cutVal
#print axioms ArcCost.orient
#print axioms ArcCost.drift
#print axioms ArcCost.center
#print axioms ArcCost.weight_pos
#print axioms ArcCost.both
#print axioms ArcCost.jump
#print axioms ArcCost.centerLength
#print axioms ArcCost.forwardBound
#print axioms ArcCost.testCut
#print axioms ArcCost.planewitness
#print axioms ArcCost.On
#print axioms ArcCost.endpoint
#print axioms ArcCost.sorted
#print axioms ArcCost.weighted
#print axioms ArcCost.fill
#print axioms ArcCost.moment
#print axioms ArcCost.meanArc
#print axioms ArcCost.Cover
#print axioms ArcCost.pad
#print axioms ArcCost.words
#print axioms R6Audit.boundedSizes
#print axioms R6Audit.clipSizes
#print axioms R6Audit.rawTensorCount
#print axioms R6Audit.printedScalar
#print axioms R6Audit.operationalLogLog
#print axioms ArcCost.Endpoint.MD.physicalD
#print axioms ArcCost.Endpoint.MD.physicalD_pos
#print axioms ArcCost.Endpoint.MD.physicalD_eq
#print axioms ArcCost.Endpoint.MD.physicalD_ratio
#print axioms ArcCost.Endpoint.MD.physicalD_lt
#print axioms ArcCost.Endpoint.MD.arcThird
#print axioms ArcCost.Endpoint.MD.arcThird_zero
#print axioms ArcCost.Endpoint.MD.arcThird_cont
#print axioms ArcCost.Endpoint.MD.arcThird_expansion
#print axioms ArcCost.Endpoint.MD.arcThird_limit
#print axioms ArcCost.Endpoint.MD.arcThird_lower
#print axioms ArcCost.Endpoint.MD.arcThird_upper
#print axioms ArcCost.Endpoint.MD.arcData
#print axioms ArcCost.Endpoint.MD.params
#print axioms ArcCost.Endpoint.MD.physicalD34
#print axioms ArcCost.Endpoint.MD.ratio34
#print axioms ArcCost.Endpoint.MD.coeff34
#print axioms ArcCost.Endpoint.MD.coeff34_pos
#print axioms ArcCost.Endpoint.MD.translate
#print axioms ArcCost.Endpoint.MD.scoreExact
#print axioms ArcCost.Endpoint.MD.Fit.admissible
#print axioms ArcCost.Endpoint.MD.Fit.ready
#print axioms ArcCost.Endpoint.MD.Fit.reserve
#print axioms ArcCost.Endpoint.MD.bitScale
#print axioms ArcCost.Endpoint.MD.cutBits
#print axioms ArcCost.Endpoint.MD.budget
#print axioms ArcCost.Endpoint.MD.bitScaleTop
#print axioms ArcCost.Endpoint.MD.bitScaleSq
#print axioms ArcCost.Endpoint.MD.bitScaleSmall
#print axioms ArcCost.Endpoint.MD.bitScaleLog
#print axioms ArcCost.Endpoint.MD.cutBitsBound
#print axioms ArcCost.Endpoint.MD.cutBitsLimit
#print axioms ArcCost.Endpoint.MD.budgetLoss
#print axioms ArcCost.Endpoint.MD.budgetScale
#print axioms ArcCost.Endpoint.MD.budgetTop
#print axioms ArcCost.Endpoint.MD.budgetLog
#print axioms ArcCost.Endpoint.MD.budgetRatio
#print axioms ArcCost.Endpoint.MD.budgetData
#print axioms ArcCost.Endpoint.MD.center
#print axioms ArcCost.Endpoint.MD.rare
#print axioms ArcCost.Endpoint.MD.αRare
#print axioms ArcCost.Endpoint.MD.βRare
#print axioms ArcCost.Endpoint.MD.margin
#print axioms ArcCost.Endpoint.MD.Fit.ltBase
#print axioms ArcCost.Endpoint.MD.Fit.refundPos
#print axioms ArcCost.Endpoint.MD.Fit.scPos
#print axioms ArcCost.Endpoint.MD.Fit.rarePos
#print axioms ArcCost.Endpoint.MD.Fit.distant
#print axioms ArcCost.Endpoint.MD.Fit.near
#print axioms ArcCost.Endpoint.MD.Fit.common
#print axioms ArcCost.Endpoint.MD.GridParams.build_cover
#print axioms ArcCost.Endpoint.MD.upperNet
#print axioms ArcCost.Endpoint.MD.quartic
#print axioms ArcCost.Endpoint.MD.rem4
#print axioms ArcCost.Endpoint.MD.marginConst
#print axioms ArcCost.Endpoint.MD.GridParams.quartic_lo
#print axioms ArcCost.Endpoint.MD.GridParams.quartic_hi
#print axioms ArcCost.Endpoint.MD.GridParams.rem4_pos
#print axioms ArcCost.Endpoint.MD.GridParams.margin_pos
#print axioms ArcCost.Endpoint.MD.GridParams.fine_width
#print axioms ArcCost.Endpoint.MD.GridParams.qa_third
#print axioms ArcCost.Endpoint.MD.GridParams.scaleBend
#print axioms ArcCost.Endpoint.MD.GridParams.scaleLip
#print axioms ArcCost.Endpoint.MD.GridParams.bent_price
#print axioms ArcCost.Endpoint.MD.GridParams.large_width
#print axioms ArcCost.Endpoint.MD.GridParams.ordinary_price
#print axioms ArcCost.Endpoint.MD.bend
#print axioms ArcCost.Endpoint.MD.bendLip
#print axioms ArcCost.Endpoint.MD.bendLip_one
#print axioms ArcCost.Endpoint.MD.bend_mono
#print axioms ArcCost.Endpoint.MD.bend_lower
#print axioms ArcCost.Endpoint.MD.bend_nonneg
#print axioms ArcCost.Endpoint.MD.bend_inverse
#print axioms ArcCost.Endpoint.MD.bend_hit
#print axioms ArcCost.Endpoint.MD.bend_distortion
#print axioms ArcCost.Endpoint.MD.BentNet
#print axioms ArcCost.Endpoint.MD.bentMesh
#print axioms ArcCost.Endpoint.MD.backup_exists
#print axioms ArcCost.Endpoint.MD.GridParams.netFactor
#print axioms ArcCost.Endpoint.MD.GridParams.lip_one
#print axioms ArcCost.Endpoint.MD.GridParams.net_exists
#print axioms ArcCost.Endpoint.MD.GridParams.map_nonneg
#print axioms ArcCost.Endpoint.MD.GridParams.map_mono
#print axioms ArcCost.Endpoint.MD.GridParams.map_high
#print axioms ArcCost.Endpoint.MD.ceilPay
#print axioms ArcCost.Endpoint.MD.stepPay
#print axioms ArcCost.Endpoint.MD.quotaValue
#print axioms ArcCost.Endpoint.MD.room
#print axioms ArcCost.Endpoint.MD.GridParams.ac
#print axioms ArcCost.Endpoint.MD.GridParams.ca
#print axioms ArcCost.Endpoint.MD.GridParams.ceilPay_pos
#print axioms ArcCost.Endpoint.MD.GridParams.stepPay_pos
#print axioms ArcCost.Endpoint.MD.GridParams.pay_nonneg
#print axioms ArcCost.Endpoint.MD.GridParams.pay_upper
#print axioms ArcCost.Endpoint.MD.GridParams.atom_lower
#print axioms ArcCost.Endpoint.MD.GridParams.speed_lower
#print axioms ArcCost.Endpoint.MD.GridParams.speed_square
#print axioms ArcCost.Endpoint.MD.GridParams.step_square
#print axioms ArcCost.Endpoint.MD.GridParams.predecessor
#print axioms ArcCost.Endpoint.MD.GridParams.q_upper
#print axioms ArcCost.Endpoint.MD.GridParams.q_lower
#print axioms ArcCost.Endpoint.MD.GridTicket
#print axioms ArcCost.Endpoint.MD.slots
#print axioms ArcCost.Endpoint.MD.pace
#print axioms ArcCost.Endpoint.MD.paid
#print axioms ArcCost.Endpoint.MD.slots_total
#print axioms ArcCost.Endpoint.MD.slots_sum
#print axioms ArcCost.Endpoint.MD.slots_upper
#print axioms ArcCost.Endpoint.MD.card_tickets
#print axioms ArcCost.Endpoint.MD.GridParams.slots_lower
#print axioms ArcCost.Endpoint.MD.GridParams.grid_cross
#print axioms ArcCost.Endpoint.MD.coeff
#print axioms ArcCost.Endpoint.MD.reward
#print axioms ArcCost.Endpoint.MD.mid
#print axioms ArcCost.Endpoint.MD.bias
#print axioms ArcCost.Endpoint.MD.penalty
#print axioms ArcCost.Endpoint.MD.sourceLog
#print axioms ArcCost.Endpoint.MD.dev
#print axioms ArcCost.Endpoint.MD.qa
#print axioms ArcCost.Endpoint.MD.cubic
#print axioms ArcCost.Endpoint.MD.adj
#print axioms ArcCost.Endpoint.MD.atom
#print axioms ArcCost.Endpoint.MD.score
#print axioms ArcCost.Endpoint.MD.radius
#print axioms ArcCost.Endpoint.MD.clear
#print axioms ArcCost.Endpoint.MD.clearAbove
#print axioms ArcCost.Endpoint.MD.penPos
#print axioms ArcCost.Endpoint.MD.incompatible
#print axioms ArcCost.Endpoint.MD.dense
#print axioms ArcCost.Endpoint.MD.varPay
#print axioms ArcCost.Endpoint.MD.charge
#print axioms ArcCost.Endpoint.MD.terminal
#print axioms ArcCost.Endpoint.MD.dominates
#print axioms ArcCost.Endpoint.MD.sumLaw
#print axioms ArcCost.Endpoint.MD.Regime.toInfinity
#print axioms ArcCost.Endpoint.MD.inversion
#print axioms ArcCost.Endpoint.MD.regimeOfCrossover
#print axioms ArcCost.Endpoint.MD.crossover
#print axioms ArcCost.Endpoint.MD.law
#print axioms ArcCost.Endpoint.MD.physical
#print axioms ArcCost.Endpoint.MD.positive
#print axioms ArcCost.Endpoint.MD.sharp
#print axioms ArcCost.Endpoint.MD.criticalBits
#print axioms ArcCost.Endpoint.MD.bitsPos
#print axioms ArcCost.Endpoint.MD.scaled
#print axioms ArcCost.Endpoint.MD.universal
#print axioms ArcCost.Endpoint.MD.cancelled
#print axioms ArcCost.Endpoint.MD.signs
#print axioms ArcCost.Endpoint.MD.burden
#print axioms ArcCost.Endpoint.MD.imageBox
#print axioms ArcCost.Endpoint.MD.pressure
#print axioms ArcCost.Endpoint.MD.speed
#print axioms ArcCost.Endpoint.MD.payBack
#print axioms ArcCost.Endpoint.MD.keep
#print axioms ArcCost.Endpoint.MD.UpperNet
#print axioms ArcCost.Endpoint.MD.tensorCount
#print axioms ArcCost.Endpoint.MD.operational
#print axioms ArcCost.Endpoint.MD.inverse
#print axioms ArcCost.Endpoint.MD.transition
#print axioms ArcCost.Endpoint.MD.example34
#print axioms ArcCost.Endpoint.MD.bStar
#print axioms ArcCost.Endpoint.MD.bp
#print axioms ArcCost.Endpoint.MD.bSq
#print axioms ArcCost.Endpoint.MD.localV
#print axioms ArcCost.Endpoint.MD.scale
#print axioms ArcCost.Endpoint.MD.refund
#print axioms ArcCost.Endpoint.MD.tilt
#print axioms ArcCost.Endpoint.MD.drift
#print axioms ArcCost.Endpoint.MD.extra
#print axioms ArcCost.Endpoint.MD.optIdentity
#print axioms ArcCost.Endpoint.MD.optTotal
#print axioms ArcCost.Endpoint.MD.nearOptimal
#print axioms ArcCost.Endpoint.MD.base
#print axioms ArcCost.Endpoint.MD.basePos
#print axioms ArcCost.Endpoint.MD.baseSq
#print axioms ArcCost.Endpoint.MD.baseReward
#print axioms ArcCost.Endpoint.MD.ScalarLaw
#print axioms ArcCost.Endpoint.MD.priceChoice
#print axioms ArcCost.Endpoint.MD.pricePay
#print axioms ArcCost.Endpoint.MD.pressureGrid
#print axioms ArcCost.Endpoint.MD.Regime.inBand
#print axioms ArcCost.Endpoint.MD.Regime.bigQ
#print axioms ArcCost.Endpoint.MD.lowerBound
#print axioms ArcCost.Endpoint.MD.PhysScalar.tail
#print axioms ArcCost.Endpoint.MD.PhysScalar.clip_penalty
#print axioms ArcCost.Endpoint.MD.PhysScalar.penalty_incr
#print axioms ArcCost.Endpoint.MD.PhysScalar.Ready.cell_raw
#print axioms ArcCost.Endpoint.MD.PhysScalar.Ready.cell
#print axioms ArcCost.Endpoint.MD.PhysScalar.Ready.trial
#print axioms ArcCost.Endpoint.MD.scalar
#print axioms ArcCost.Endpoint.MD.PhysScalar.lin_bnd
#print axioms ArcCost.Endpoint.MD.PhysScalar.sq_bnd
#print axioms ArcCost.Endpoint.MD.PhysScalar.phi_close
#print axioms ArcCost.Endpoint.MD.PhysScalar.G_anti
#print axioms ArcCost.Endpoint.MD.PhysScalar.exp_gap
#print axioms ArcCost.Endpoint.MD.PhysScalar.w
#print axioms ArcCost.Endpoint.MD.PhysScalar.remB
#print axioms ArcCost.Endpoint.MD.PhysScalar.phi_identity
#print axioms ArcCost.Endpoint.MD.PhysScalar.far_identity
#print axioms ArcCost.Endpoint.MD.PhysScalar.shift_identity
#print axioms ArcCost.Endpoint.MD.PhysScalar.box_gap
#print axioms ArcCost.Endpoint.MD.PhysScalar.gam
#print axioms ArcCost.Endpoint.MD.PhysScalar.tangent_gap
#print axioms ArcCost.Endpoint.MD.PhysScalar.tangent_sq
#print axioms ArcCost.Endpoint.MD.PhysScalar.gap_small
#print axioms ArcCost.Endpoint.MD.PhysScalar.displaced
#print axioms ArcCost.Endpoint.MD.PhysScalar.u
#print axioms ArcCost.Endpoint.MD.PhysScalar.k
#print axioms ArcCost.Endpoint.MD.PhysScalar.p
#print axioms ArcCost.Endpoint.MD.PhysScalar.P
#print axioms ArcCost.Endpoint.MD.PhysScalar.Q
#print axioms ArcCost.Endpoint.MD.PhysScalar.dP
#print axioms ArcCost.Endpoint.MD.PhysScalar.dQ
#print axioms ArcCost.Endpoint.MD.PhysScalar.phi
#print axioms ArcCost.Endpoint.MD.PhysScalar.G
#print axioms ArcCost.Endpoint.MD.PhysScalar.P_diff
#print axioms ArcCost.Endpoint.MD.PhysScalar.Q_diff
#print axioms ArcCost.Endpoint.MD.PhysScalar.P_eq
#print axioms ArcCost.Endpoint.MD.PhysScalar.P_shift
#print axioms ArcCost.Endpoint.MD.PhysScalar.p_eq
#print axioms ArcCost.Endpoint.MD.PhysScalar.Q_eq
#print axioms ArcCost.Endpoint.MD.PhysScalar.Q_zero
#print axioms ArcCost.Endpoint.MD.PhysScalar.Bnd
#print axioms ArcCost.Endpoint.MD.PhysScalar.bC
#print axioms ArcCost.Endpoint.MD.PhysScalar.bS
#print axioms ArcCost.Endpoint.MD.PhysScalar.bU
#print axioms ArcCost.Endpoint.MD.PhysScalar.badd
#print axioms ArcCost.Endpoint.MD.PhysScalar.bneg
#print axioms ArcCost.Endpoint.MD.PhysScalar.bsub
#print axioms ArcCost.Endpoint.MD.PhysScalar.babs
#print axioms ArcCost.Endpoint.MD.PhysScalar.bmul
#print axioms ArcCost.Endpoint.MD.PhysScalar.bpow
#print axioms ArcCost.Endpoint.MD.PhysScalar.bmax
#print axioms ArcCost.Endpoint.MD.PhysScalar.bP
#print axioms ArcCost.Endpoint.MD.PhysScalar.bQ
#print axioms ArcCost.Endpoint.MD.PhysScalar.bdP
#print axioms ArcCost.Endpoint.MD.PhysScalar.bdQ
#print axioms ArcCost.Endpoint.MD.PhysScalar.localMax
#print axioms ArcCost.Endpoint.MD.PhysScalar.localBound
#print axioms ArcCost.Endpoint.MD.PhysScalar.box_of_bound
#print axioms ArcCost.Endpoint.MD.PhysScalar.logPow
#print axioms ArcCost.Endpoint.MD.PhysScalar.prepare
#print axioms ArcCost.Endpoint.MD.PhysScalar.Ready.mass
#print axioms ArcCost.Endpoint.MD.sumBound
#print axioms ArcCost.Endpoint.MD.pointTilt
#print axioms ArcCost.Endpoint.MD.fromCover
#print axioms ArcCost.Endpoint.MD.upperBound
#print axioms R6Audit.nondegenerate
#print axioms R6Audit.oneNonzero
#print axioms R6Audit.deepCounts
#print axioms R6Audit.deepTensor
#print axioms R6Audit.deepInverse
#print axioms R6Audit.rateDeep
#print axioms R6Audit.gridRetained
#print axioms R6Audit.priceRetained
#print axioms R6Audit.pressureRetained
#print axioms R6Audit.lowerRetained
#print axioms ArcCost.Endpoint.Wide.stoppedCover
#print axioms ArcCost.Endpoint.Wide.Q
#print axioms ArcCost.Endpoint.Wide.speed
#print axioms ArcCost.Endpoint.Wide.gap
#print axioms ArcCost.Endpoint.Wide.ceilingGap
#print axioms ArcCost.Endpoint.Wide.stopped
#print axioms ArcCost.Endpoint.Wide.shiftOK
#print axioms ArcCost.Endpoint.Wide.shifted
#print axioms ArcCost.Endpoint.Wide.err
#print axioms ArcCost.Endpoint.Wide.invertWide
#print axioms ArcCost.Endpoint.Wide.invertWideBounded
#print axioms ArcCost.Endpoint.Wide.invertWideSmall
#print axioms ArcCost.Endpoint.Wide.invertWideSlope
#print axioms ArcCost.Endpoint.Wide.physical
#print axioms ArcCost.Endpoint.Wide.tensorCount
#print axioms ArcCost.Endpoint.Wide.inverse
#print axioms ArcCost.Endpoint.Wide.boundedInverse
#print axioms ArcCost.Endpoint.Wide.logSlope
#print axioms ArcCost.Endpoint.Wide.operational
#print axioms ArcCost.Endpoint.Wide.tiltParam
#print axioms ArcCost.Endpoint.Wide.allowance
#print axioms ArcCost.Endpoint.Wide.mass
#print axioms ArcCost.Endpoint.Wide.tail
#print axioms ArcCost.Endpoint.Wide.scaleIdentity
#print axioms ArcCost.Endpoint.Wide.shellOne
#print axioms ArcCost.Endpoint.Wide.shellDiff
#print axioms ArcCost.Endpoint.Wide.shells
#print axioms ArcCost.Endpoint.Wide.pointTilt
#print axioms ArcCost.Endpoint.Wide.constPart
#print axioms ArcCost.Endpoint.Wide.costLog
#print axioms ArcCost.Endpoint.Wide.linearAllowance
#print axioms ArcCost.Endpoint.Wide.smallShift
#print axioms ArcCost.Endpoint.Wide.shiftedUpper
#print axioms ArcCost.Endpoint.Wide.WideLaw
#print axioms ArcCost.Endpoint.Wide.combine
#print axioms ArcCost.Endpoint.Wide.window
#print axioms ArcCost.Endpoint.Wide.squareWindow
#print axioms ArcCost.Endpoint.Wide.witness
#print axioms ArcCost.Endpoint.Wide.witnessLaw
#print axioms ArcCost.Endpoint.Wide.witnessDrop
#print axioms ArcCost.Endpoint.Wide.sharpness
#print axioms ArcCost.Counter.cut_net
#print axioms ArcCost.Counter.sum_cut
#print axioms ArcCost.Counter.ExactMaps
#print axioms ArcCost.Counter.scheme_iff_maps
#print axioms ArcCost.Counter.A
#print axioms ArcCost.Counter.B
#print axioms ArcCost.Counter.C
#print axioms ArcCost.Counter.D
#print axioms ArcCost.Counter.a
#print axioms ArcCost.Counter.b
#print axioms ArcCost.Counter.p
#print axioms ArcCost.Counter.q
#print axioms ArcCost.Counter.tree
#print axioms ArcCost.Counter.atD
#print axioms ArcCost.Counter.bits
#print axioms ArcCost.Counter.prescribed
#print axioms ArcCost.Counter.target_cut
#print axioms ArcCost.Counter.source_cut
#print axioms ArcCost.Counter.term_bound
#print axioms ArcCost.Counter.no_slow
#print axioms ArcCost.Counter.maps_bound
#print axioms ArcCost.Counter.no_single
#print axioms ArcCost.Counter.positive
#print axioms ArcCost.Counter.totals
#print axioms ArcCost.Counter.cost
#print axioms ArcCost.Counter.covers
#print axioms ArcCost.Counter.budget
#print axioms ArcCost.Counter.PrescribedFlexible
#print axioms ArcCost.Counter.impossible
#print axioms ArcCost.Counter.counterexample
#print axioms CriticalLists.tail
#print axioms CriticalLists.uniform
#print axioms CriticalLists.tensor
#print axioms PhysicalReferee.clippedCount
#print axioms PhysicalReferee.calibration
#print axioms PhysicalReferee.actual
#print axioms PhysicalReferee.recenter
#print axioms ArcCost.Endpoint.MD.CritInv.band
#print axioms ArcCost.Endpoint.MD.CritInv.centered
#print axioms ArcCost.Endpoint.MD.CritInv.criticalEq
#print axioms ArcCost.Endpoint.MD.CritInv.crossSmall
#print axioms ArcCost.Endpoint.MD.CritInv.factor
#print axioms ArcCost.Endpoint.MD.CritInv.factorPos
#print axioms ArcCost.Endpoint.MD.CritInv.floorSmall
#print axioms ArcCost.Endpoint.MD.CritInv.largeX
#print axioms ArcCost.Endpoint.MD.CritInv.logPower
#print axioms ArcCost.Endpoint.MD.CritInv.logShift
#print axioms ArcCost.Endpoint.MD.CritInv.offset
#print axioms ArcCost.Endpoint.MD.CritInv.probeBand
#print axioms ArcCost.Endpoint.MD.CritInv.probeSpec
#print axioms ArcCost.Endpoint.MD.CritInv.probeX
#print axioms ArcCost.Endpoint.MD.CritInv.quadShift
#print axioms ArcCost.Endpoint.MD.CritInv.ratio
#print axioms ArcCost.Endpoint.MD.CritInv.residual
#print axioms ArcCost.Endpoint.MD.CritInv.residualLimit
#print axioms ArcCost.Endpoint.MD.CritInv.shift
#print axioms ArcCost.Endpoint.MD.CritInv.trialX
#print axioms ArcCost.Endpoint.MD.CritLow.boundedErrors
#print axioms ArcCost.Endpoint.MD.CritLow.fourth
#print axioms ArcCost.Endpoint.MD.CritLow.fourthBound
#print axioms ArcCost.Endpoint.MD.CritLow.fourthExpansion
#print axioms ArcCost.Endpoint.MD.CritLow.largePrice
#print axioms ArcCost.Endpoint.MD.CritLow.loss
#print axioms ArcCost.Endpoint.MD.CritLow.payReserve
#print axioms ArcCost.Endpoint.MD.CritLow.physicalTrial
#print axioms ArcCost.Endpoint.MD.CritLow.polySmall
#print axioms ArcCost.Endpoint.MD.CritLow.prepareSharp
#print axioms ArcCost.Endpoint.MD.CritLow.priceReserve
#print axioms ArcCost.Endpoint.MD.CritLow.sharpTrial
#print axioms ArcCost.Endpoint.MD.CritLow.slack
#print axioms ArcCost.Endpoint.MD.CritLow.smallRatio
#print axioms ArcCost.Endpoint.MD.CritLow.varyingGrid
#print axioms ArcCost.Endpoint.MD.GridParams.injectTicket
#print axioms ArcCost.Endpoint.MD.GridParams.speedTrimHi
#print axioms ArcCost.Endpoint.MD.GridParams.speedTrimLo
#print axioms ArcCost.Endpoint.MD.GridParams.speedTrimSq
#print axioms ArcCost.Endpoint.MD.GridParams.trimBuild
#print axioms ArcCost.Endpoint.MD.GridParams.trimCross
#print axioms ArcCost.Endpoint.MD.GridParams.trimFine
#print axioms ArcCost.Endpoint.MD.GridParams.trimPred
#print axioms ArcCost.Endpoint.MD.GridParams.trimQuotaHi
#print axioms ArcCost.Endpoint.MD.GridParams.trimQuotaLe
#print axioms ArcCost.Endpoint.MD.GridParams.trimQuotaLo
#print axioms ArcCost.Endpoint.MD.GridParams.trimSquareStep
#print axioms ArcCost.Endpoint.MD.Refined.Tip
#print axioms ArcCost.Endpoint.MD.Refined.Tip.F
#print axioms ArcCost.Endpoint.MD.Refined.Tip.H
#print axioms ArcCost.Endpoint.MD.Refined.Tip.J
#print axioms ArcCost.Endpoint.MD.Refined.Tip.U
#print axioms ArcCost.Endpoint.MD.Refined.Tip.accepts
#print axioms ArcCost.Endpoint.MD.Refined.Tip.alpha
#print axioms ArcCost.Endpoint.MD.Refined.Tip.beta
#print axioms ArcCost.Endpoint.MD.Refined.Tip.biasTerm
#print axioms ArcCost.Endpoint.MD.Refined.Tip.casesOn
#print axioms ArcCost.Endpoint.MD.Refined.Tip.ctorIdx
#print axioms ArcCost.Endpoint.MD.Refined.Tip.gain
#print axioms ArcCost.Endpoint.MD.Refined.Tip.kernel
#print axioms ArcCost.Endpoint.MD.Refined.Tip.kernelBound
#print axioms ArcCost.Endpoint.MD.Refined.Tip.kernelNN
#print axioms ArcCost.Endpoint.MD.Refined.Tip.kernelOne
#print axioms ArcCost.Endpoint.MD.Refined.Tip.mk
#print axioms ArcCost.Endpoint.MD.Refined.Tip.mk.inj
#print axioms ArcCost.Endpoint.MD.Refined.Tip.mk.injEq
#print axioms ArcCost.Endpoint.MD.Refined.Tip.mk.noConfusion
#print axioms ArcCost.Endpoint.MD.Refined.Tip.mk.sizeOf_spec
#print axioms ArcCost.Endpoint.MD.Refined.Tip.noConfusion
#print axioms ArcCost.Endpoint.MD.Refined.Tip.noConfusionType
#print axioms ArcCost.Endpoint.MD.Refined.Tip.normalizer
#print axioms ArcCost.Endpoint.MD.Refined.Tip.rec
#print axioms ArcCost.Endpoint.MD.Refined.Tip.recOn
#print axioms ArcCost.Endpoint.MD.Refined.Tip.t
#print axioms ArcCost.Endpoint.MD.Refined.Tip.valid
#print axioms ArcCost.Endpoint.MD.Refined.Tip.z
#print axioms ArcCost.Endpoint.MD.Refined.Tip.τ
#print axioms ArcCost.Endpoint.MD.Refined.acceptsOne
#print axioms ArcCost.Endpoint.MD.Refined.band
#print axioms ArcCost.Endpoint.MD.Refined.boundB
#print axioms ArcCost.Endpoint.MD.Refined.cap
#print axioms ArcCost.Endpoint.MD.Refined.capValid
#print axioms ArcCost.Endpoint.MD.Refined.costTilt
#print axioms ArcCost.Endpoint.MD.Refined.costTilt_nonneg
#print axioms ArcCost.Endpoint.MD.Refined.far
#print axioms ArcCost.Endpoint.MD.Refined.farH
#print axioms ArcCost.Endpoint.MD.Refined.farValid
#print axioms ArcCost.Endpoint.MD.Refined.liftB
#print axioms ArcCost.Endpoint.MD.Refined.massBound
#print axioms ArcCost.Endpoint.MD.Refined.near
#print axioms ArcCost.Endpoint.MD.Refined.nearValid
#print axioms ArcCost.Endpoint.MD.Refined.spanB
#print axioms ArcCost.Endpoint.MD.Refined.thin
#print axioms ArcCost.Endpoint.MD.Refined.threeKernels
#print axioms ArcCost.Endpoint.MD.Refined.trDelta
#print axioms ArcCost.Endpoint.MD.Refined.trVal
#print axioms ArcCost.Endpoint.MD.Refined.tune
#print axioms ArcCost.Endpoint.MD.Refined.weight
#print axioms ArcCost.Endpoint.MD.Refined.weightReady
#print axioms ArcCost.Endpoint.MD.TightTicket
#print axioms ArcCost.Endpoint.MD.backupScale
#print axioms ArcCost.Endpoint.MD.backupScalePos
#print axioms ArcCost.Endpoint.MD.card_tightTickets
#print axioms ArcCost.Endpoint.MD.critAnti
#print axioms ArcCost.Endpoint.MD.critBackupScale
#print axioms ArcCost.Endpoint.MD.critCover
#print axioms ArcCost.Endpoint.MD.critInvert
#print axioms ArcCost.Endpoint.MD.critLower
#print axioms ArcCost.Endpoint.MD.critPush
#print axioms ArcCost.Endpoint.MD.critSmall
#print axioms ArcCost.Endpoint.MD.critUniform
#print axioms ArcCost.Endpoint.MD.critUpper
#print axioms ArcCost.Endpoint.MD.critical34
#print axioms ArcCost.Endpoint.MD.criticalActual
#print axioms ArcCost.Endpoint.MD.criticalCount
#print axioms ArcCost.Endpoint.MD.criticalResidual
#print axioms ArcCost.Endpoint.MD.sqTrim
#print axioms ArcCost.Endpoint.MD.tight
#print axioms ArcCost.Endpoint.MD.tightCount
#print axioms ArcCost.Endpoint.MD.totalScore
#print axioms ArcCost.Endpoint.MD.trimBackup
#print axioms ArcCost.Endpoint.MD.trimQ
#print axioms ArcCost.Endpoint.MD.trimRise
#print axioms ArcCost.Endpoint.MD.trimSpeed
#print axioms ArcCost.Endpoint.MD.trimStep
#print axioms ArcCost.Endpoint.MD.trimV
#print axioms ArcCost.Endpoint.MD.trimmedNet
