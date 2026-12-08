.DEFAULT_GOAL := verify
ATLAS_ROOT := $(abspath ../../..)
SSPROVE_HOME ?= $(ATLAS_ROOT)/tools/ssprove-fstar
EVERPARSE_HOME ?= $(ATLAS_ROOT)/tools/everparse
HACL_PULSE_HOME ?= $(ATLAS_ROOT)/tools/hacl-pulse
FSTAR_EXE ?= $(EVERPARSE_HOME)/opt/FStar/bin/fstar.exe
SPEC_DIRS := $(shell find $(ATLAS_ROOT)/src/spec -type d)
HACL_DIRS := $(HACL_PULSE_HOME)/lib $(HACL_PULSE_HOME)/spec \
	$(shell find $(HACL_PULSE_HOME)/code -type d)
INCLUDES := . ../tls ../tls/_cache $(SSPROVE_HOME)/src \
	$(ATLAS_ROOT)/src/impl $(ATLAS_ROOT)/src/impl/extern $(ATLAS_ROOT)/common \
	$(ATLAS_ROOT)/generated $(ATLAS_ROOT)/generated/cache $(SPEC_DIRS) $(HACL_DIRS) $(HACL_PULSE_HOME)/obj/cache \
	$(EVERPARSE_HOME)/lib/everparse/lowparse \
	$(EVERPARSE_HOME)/lib/everparse/asn1/spec $(EVERPARSE_HOME)/lib/everparse/asn1/pulse
FSTAR := SSPROVE_HOME="$(SSPROVE_HOME)" FSTAR_EXE="$(FSTAR_EXE)" bash ../tls/fstar.sh \
	$(OTHERFLAGS) --cache_checked_modules --cache_dir _cache --z3rlimit 10 \
	--already_cached 'Prims,FStar,Pulse,PulseCore,Spec,Hacl,LowParse,ASN1,SSProve,TLS +TLS13.Wire.Generated' \
	$(addprefix --include ,$(INCLUDES))
SOURCES := $(wildcard *.fst *.fsti) \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.HandshakeSideInput.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.DrainReplay.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.Driver.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.Driver.Close.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.Driver.Send.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.Driver.Receive.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.Driver.Interrupted.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.ActionTrace.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.HandshakeTrace.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.HandshakeTrace.Workflow.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.HandshakeTrace.Output.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Client.HandshakeTrace.Current.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.Driver.Interrupted.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.Driver.Local.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.HandshakeTrace.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.HandshakeTrace.Output.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.HandshakeTrace.Current.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.Driver.BufferedAccept.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.Driver.BufferedClose.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.Driver.BufferedSend.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.Driver.BufferedReceive.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.Driver.fst \
	$(ATLAS_ROOT)/src/impl/TLS13.Impl.Server.Driver.BufferedTopHandshake.fst

# Superseded pre-reveal ideal-install route (old CoreTest.at_cut API); kept for reference.
SOURCES := $(filter-out Atlas.KeySchedule.ActiveAppIdealInstall.fst Atlas.KeySchedule.ActiveAppPeerIdeal.fst,$(SOURCES))

.depend: $(SOURCES) Makefile ../tls/fstar.sh
	@mkdir -p _cache
	$(FSTAR) --dep full $(SOURCES) --output_deps_to $@

include .depend

# Set before dependencies are loaded: unrelated ambient SMT roots retain
# discriminators without their projector declarations in the pinned verifier.
_cache/Atlas.KeySchedule.ActivePairPendingScore.fst.checked _cache/Atlas.KeySchedule.ActivePairWriterTurns.fst.checked \
_cache/Atlas.KeySchedule.ActivePairJointState.fst.checked _cache/Atlas.KeySchedule.ActivePairJointEntry.fst.checked \
_cache/Atlas.KeySchedule.ActivePairReaderDispatch.fst.checked _cache/Atlas.KeySchedule.ActivePairReaderContinuation.fst.checked \
_cache/Atlas.KeySchedule.ActivePairJointRead.fst.checked _cache/Atlas.KeySchedule.ActivePairInstalledInduction.fst.checked \
_cache/Atlas.KeySchedule.ActivePairInstalledKernel.fst.checked _cache/Atlas.KeySchedule.ActivePairPendingKeys.fst.checked \
_cache/Atlas.KeySchedule.ActivePairPendingWriter.fst.checked _cache/Atlas.KeySchedule.ActivePairTailScore.fst.checked \
_cache/Atlas.KeySchedule.ActivePairIssuedComparison.fst.checked _cache/Atlas.KeySchedule.ActivePairStartupFlightScore.fst.checked \
_cache/Atlas.KeySchedule.ActivePairNativeSecurity.fst.checked _cache/Atlas.KeySchedule.ActiveAppNomination.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppHiddenPair.fst.checked _cache/Atlas.KeySchedule.ActiveAppIssueContinuation.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppAddressTest.fst.checked _cache/Atlas.KeySchedule.ActiveAppSimulatorFrame.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppSuffixLoss.fst.checked _cache/Atlas.KeySchedule.ActiveAppMasterPrefix.fst.checked \
_cache/Atlas.KeySchedule.ActiveNativeStartupInstance.fst.checked _cache/Atlas.KeySchedule.ActiveAppCollisionCoupling.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppGuardedTest.fst.checked _cache/Atlas.KeySchedule.ActiveAppFirstIssue.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppChosenOrigin.fst.checked _cache/Atlas.KeySchedule.ActiveAppOriginBound.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOrderedIssue.fst.checked _cache/Atlas.KeySchedule.ActiveAppPlanBind.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPlanGame.fst.checked _cache/Atlas.KeySchedule.ActiveAppReportStore.fst.checked \
_cache/Atlas.KeySchedule.ActiveNamedOfferLaw.fst.checked _cache/Atlas.KeySchedule.ActiveClassicalEndpoints.fst.checked \
_cache/Atlas.KeySchedule.ActiveClientFinishedLaw.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalPreplay.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalRefreshCut.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalStartupCut.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferRefresh.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferRefreshNative.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferSchedule.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferRefreshStamp.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferRefreshCommit.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferBoundaryRoute.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferKeyBoundary.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferAcceptanceBoundary.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferReachability.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferIssuedEntry.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferIssuedProgram.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferRealBound.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferIdealWait.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferIdealPrefix.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferPublicPeer.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferChargedMass.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferProtectedBoundary.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferHandlers.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferCoverage.fst.checked \
_cache/Atlas.KeySchedule.ActiveOfferValidity.fst.checked \
_cache/Atlas.KeySchedule.ActiveRecordDirections.fst.checked \
_cache/Atlas.KeySchedule.ActiveRecordAddressCommit.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalClientProjection.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalPendingDispatch.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalReaderDispatch.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalWriterDispatch.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalLiveWriter.fsti.checked _cache/Atlas.KeySchedule.ActiveClassicalLiveWriter.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalServerDispatch.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalPairDispatch.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalPairLocal.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalHandshakeBound.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalWitness.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalRecordBound.fst.checked \
_cache/Atlas.KeySchedule.ActiveSharedFlight.fst.checked \
_cache/Atlas.KeySchedule.ActiveServerFinishedInterpreter.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReportBudget.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppCoreTest.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppAfterReads.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppIdealInstall.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppNominationJoint.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppQuiet.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientTicket.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppShareOrigin.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppShareRisk.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppShareRounds.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppStartupLedger.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPeerCombine.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPeerHandshake.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPeerFlight.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppRefreshLedger.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppTurnRisk.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPeerWriter.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPeerIdeal.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppDiverged.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppScheduler.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPeerHistory.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPrefixWalk.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPrefixTest.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppUnread.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppControllerUnread.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppApart.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppFlightPlan.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppController.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppFlightCache.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppCachedWalk.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppCachedStartup.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientReplay.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientNames.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReadAccept.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppFlightWrite.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppProtectedWrite.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppWriterReplay.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppWriterSign.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppWriterAgreement.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOriginWalk.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOriginStartup.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppDispatchNormal.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOriginDispatch.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOriginIngress.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOriginRouting.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOriginWriter.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOriginFinished.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppControllerBudget.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientOfferTurn.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientOfferSeed.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientOfferDH.fst.checked \
_cache/Atlas.KeySchedule.ActiveClientPostAccept.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientWriteKey.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientRegistration.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientDispatch.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientKeyed.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientTracks.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientLive.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientKeyTurn.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientReadTurn.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientMissTurn.fst.checked \
_cache/Atlas.KeySchedule.ActiveClientHelloStable.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientReadKey.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReadExact.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReadSim.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReadWait.fst.checked \
_cache/Atlas.KeySchedule.ActiveClientPeerLeaf.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReadLocal.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientPrimaryDH.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientPrimaryTurn.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppBackedRefresh.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppBackedCursor.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppBackedController.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppBackedWalk.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReplayDomain.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReplayWalk.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReachableCells.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppFirstInstallReplay.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppIngressReplay.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppRefusalCommand.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppRefusedState.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppRefusedTurn.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppSealedCoupling.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppServerTailReplay.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppServerTailDispatch.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppStreamLaw.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppStreamResample.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppSealedReveal.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppOfferExponents.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppMissCombine.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppSealedSecrecy.fst.checked \
_cache/Atlas.KeySchedule.ActiveInstalledReaderBounds.fsti.checked _cache/Atlas.KeySchedule.ActiveInstalledReaderBounds.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalFirstReport.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalStartupBound.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalServerProjection.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalSampled.fst.checked \
_cache/Atlas.KeySchedule.ActiveClientInterpreter.fst.checked \
_cache/Atlas.KeySchedule.ActiveEndpointInterpreter.fst.checked \
_cache/Atlas.KeySchedule.X25519Preimage.fst.checked \
_cache/Atlas.KeySchedule.ActiveSeedTable.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppSeedCells.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppMissCovered.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientCoverage.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReplyTotal.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppTopSecrecy.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppTurnCoverage.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppBudgetSum.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppExposureGrowth.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppBudgetBound.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppBoundedSecrecy.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppShareCount.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppExplicitSecrecy.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientCarries.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppClientCovered.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppWalkCoverage.fst.checked \
_cache/Atlas.KeySchedule.ActiveServerHelloStable.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppApartState.fst.checked \
_cache/Atlas.KeySchedule.ActiveServerApartStable.fst.checked \
_cache/Atlas.KeySchedule.ActiveServerApartDrive.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppApartTag.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppApartStore.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppApartWalk.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppServerSourced.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppReplayApart.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppApartBudget.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppServerPresence.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPresenceLeaves.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPresenceKeeps.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppPresenceRoutes.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppApartCoverage.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppServerComplete.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppServerFull.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppServerCovered.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppServerLive.fst.checked \
_cache/Atlas.KeySchedule.ActiveSharedStartup.fst.checked \
_cache/Atlas.KeySchedule.ActivePairPendingKeys.fst.checked \
_cache/Atlas.KeySchedule.ActivePairInstalledInduction.fst.checked \
_cache/Atlas.KeySchedule.ActivePairJointEntry.fst.checked \
_cache/Atlas.KeySchedule.ActivePairRefreshMaterial.fst.checked \
_cache/Atlas.KeySchedule.ActivePairInstallScore.fst.checked \
_cache/Atlas.KeySchedule.ActivePairTailScore.fst.checked \
_cache/Atlas.KeySchedule.ActivePairReceiptCharge.fst.checked \
_cache/Atlas.KeySchedule.ActivePairWriterInstallRound.fst.checked \
_cache/Atlas.KeySchedule.ActivePairEarlyPeer.fst.checked \
_cache/Atlas.KeySchedule.ActivePairSetupInstall.fst.checked \
_cache/Atlas.KeySchedule.ActiveSharedWait.fst.checked \
_cache/Atlas.KeySchedule.ActivePairCutName.fst.checked \
_cache/Atlas.KeySchedule.ActivePairWriterSteps.fst.checked \
_cache/Atlas.KeySchedule.ActivePairCut.fst.checked \
_cache/Atlas.KeySchedule.ActivePairOfferJournal.fst.checked \
_cache/Atlas.KeySchedule.ActivePairProductionCommit.fst.checked \
_cache/Atlas.KeySchedule.ActivePairInstallBoundary.fst.checked \
_cache/Atlas.KeySchedule.ActiveAppRevealTail.fst.checked \
_cache/Atlas.KeySchedule.ActiveClassicalAuthentication.fst.checked \
_cache/Atlas.KeySchedule.ActiveUsableParameters.fst.checked: private MODULE_FLAGS := --ext context_pruning_no_ambients
_cache/Atlas.KeySchedule.ActiveEndToEnd.fst.checked: private MODULE_FLAGS := --ext context_pruning_no_ambients

# Proof-heavy modules that need extra rlimit under load (on top of pruning).
_cache/Atlas.KeySchedule.ActiveExplicitRecordBound.fst.checked: private MODULE_FLAGS := --ext context_pruning_no_ambients --z3rlimit_factor 4
_cache/Atlas.KeySchedule.PairedHandshakeNative.fst.checked: private MODULE_FLAGS += --z3rlimit_factor 8
SLOW_MODULES := \
  Atlas.KeySchedule.ActiveAppBudgetBound \
  Atlas.KeySchedule.ActiveAppClientRegistration \
  Atlas.KeySchedule.ActiveAppOriginFinished \
  Atlas.KeySchedule.ActivePairStartupCut \
  Atlas.KeySchedule.ActiveRefreshReplay \
  Atlas.KeySchedule.HandshakePublicOutput \
  Atlas.KeySchedule.ActiveAppSuffixLoss \
  Atlas.KeySchedule.ActiveClientHelloStable \
  Atlas.KeySchedule.ActiveServerFinishedWrite \
  Atlas.KeySchedule.ActivePairHello \
  Atlas.KeySchedule.PeerClientHelloTransport \
  Atlas.KeySchedule.ReadReplay \
  Atlas.KeySchedule.ServerReceive \
  Atlas.KeySchedule.ActiveAppClientDispatch \
  Atlas.KeySchedule.ActiveAppClientKeyTurn \
  Atlas.KeySchedule.ActiveAppClientOfferTurn \
  Atlas.KeySchedule.ActiveAppClientPrimaryTurn \
  Atlas.KeySchedule.ActiveAppClientTracks \
  Atlas.KeySchedule.ActiveAppController \
  Atlas.KeySchedule.ActiveAppExposureGrowth \
  Atlas.KeySchedule.ActiveAppIngressReplay \
  Atlas.KeySchedule.ActiveAppOriginDispatch \
  Atlas.KeySchedule.ActiveAppRefreshLedger \
  Atlas.KeySchedule.ActiveAppRefusedTurn \
  Atlas.KeySchedule.ActiveAppSeedCells \
  Atlas.KeySchedule.ActiveAppStartupLedger \
  Atlas.KeySchedule.ActiveAppWriterAgreement \
  Atlas.KeySchedule.ActiveAppWriterSign \
  Atlas.KeySchedule.ActiveClassicalServerDispatch \
  Atlas.KeySchedule.ActiveOfferHandlers \
  Atlas.KeySchedule.ActiveOfferIssuedEntry \
  Atlas.KeySchedule.ActiveOfferIssuedProgram \
  Atlas.KeySchedule.ActiveOfferReachability \
  Atlas.KeySchedule.ActiveOfferRefreshCommit \
  Atlas.KeySchedule.ActivePairIssuedComparison \
  Atlas.KeySchedule.ActivePairStartupFlightScore \
  Atlas.KeySchedule.ActiveAppWriterReplay
$(addprefix _cache/,$(addsuffix .fst.checked,$(SLOW_MODULES))): private MODULE_FLAGS += --z3rlimit_factor 4

_cache/%.checked:
	$(FSTAR) $(MODULE_FLAGS) $<

.PHONY: verify
verify: $(ALL_CHECKED_FILES)
	@$(FSTAR) --version >/dev/null

# Only the client offer differs. Keep the KEX interface abstract for all
# callers, and never write the alternative implementation to the default cache.
CLASSICAL_DIR := _cache/classical
CLASSICAL_KEX := $(CLASSICAL_DIR)/TLS13.KEX.fst
CLASSICAL_FSTAR = $(subst --cache_dir _cache,--cache_dir $(CLASSICAL_DIR),$(FSTAR)) \
	--include $(CLASSICAL_DIR) --ext context_pruning_no_ambients

$(CLASSICAL_KEX): $(ATLAS_ROOT)/src/impl/TLS13.KEX.fst profiles/classical-client.patch
	@mkdir -p $(CLASSICAL_DIR)
	patch --batch --fuzz=0 -o $@.tmp $< profiles/classical-client.patch
	mv $@.tmp $@

.PHONY: verify-classical
verify-classical: verify $(CLASSICAL_KEX)
	@find _cache -maxdepth 1 -type f -name '*.checked' ! -name 'TLS13.KEX.fst.checked' \
		-exec cp -p --reflink=auto -t $(CLASSICAL_DIR) -- {} +
	$(CLASSICAL_FSTAR) $(CLASSICAL_KEX)
	@test -s $(CLASSICAL_DIR)/TLS13.KEX.fst.checked
	$(CLASSICAL_FSTAR) --include profiles $(abspath profiles/Atlas.KeySchedule.ClassicalBuild.fsti)
	$(CLASSICAL_FSTAR) --include profiles $(abspath profiles/Atlas.KeySchedule.ClassicalBuild.fst)
	$(CLASSICAL_FSTAR) --include profiles $(abspath profiles/Atlas.KeySchedule.ClassicalSecurity.fst)
	$(CLASSICAL_FSTAR) --include profiles $(abspath profiles/Atlas.KeySchedule.TLS13EndToEnd.fsti)
	$(CLASSICAL_FSTAR) --include profiles $(abspath profiles/Atlas.KeySchedule.TLS13EndToEnd.fst)
