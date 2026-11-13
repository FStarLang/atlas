.DEFAULT_GOAL := verify

ATLAS_ROOT := $(abspath ../../..)
SSPROVE_HOME ?= $(ATLAS_ROOT)/tools/ssprove-fstar
FSTAR_EXE ?= $(ATLAS_ROOT)/tools/everparse/opt/FStar/bin/fstar.exe
CACHE_DIR := _cache
FSTAR_FLAGS := $(OTHERFLAGS) --cache_checked_modules --cache_dir $(CACHE_DIR) \
	--already_cached Prims,FStar --include $(SSPROVE_HOME)/src \
	--include . --include tests --warn_error +241 --z3rlimit 10
FSTAR := SSPROVE_HOME="$(SSPROVE_HOME)" FSTAR_EXE="$(FSTAR_EXE)" bash ./fstar.sh $(FSTAR_FLAGS)
SOURCES := $(wildcard *.fst tests/*.fst)

.depend: $(SOURCES) Makefile fstar.sh
	@mkdir -p $(CACHE_DIR)
	$(FSTAR) --dep full $(SOURCES) --output_deps_to $@

ifneq ($(MAKECMDGOALS),clean)
include .depend
endif

$(CACHE_DIR)/%.checked:
	$(FSTAR) $<

.PHONY: verify test clean
verify: $(ALL_CHECKED_FILES)
	@$(FSTAR) --version >/dev/null

test: verify
	SSPROVE_HOME="$(SSPROVE_HOME)" FSTAR_EXE="$(FSTAR_EXE)" bash ./check-negative.sh

clean:
	rm -f .depend
	@if [ -d $(CACHE_DIR) ]; then find $(CACHE_DIR) -maxdepth 1 -type f -name '*.checked' -delete; fi
