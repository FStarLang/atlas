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

.depend: $(SOURCES) Makefile ../tls/fstar.sh
	@mkdir -p _cache
	$(FSTAR) --dep full $(SOURCES) --output_deps_to $@

include .depend

_cache/%.checked:
	$(FSTAR) $<

.PHONY: verify
verify: $(ALL_CHECKED_FILES)
	@$(FSTAR) --version >/dev/null
